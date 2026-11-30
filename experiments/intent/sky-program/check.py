"""Check a submitted sky-localization program against the published ten-field record."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REFERENCE = HERE / "localization.sciir"
sys.path.insert(0, str(ROOT / "reader"))
from program import Program

REFERENCE_SHA256 = "75f3d0b2fb50eb5e345e42c7d2475bd14b4b89732cb33c79ed6169024293f476"


def field_id(case):
    return case.replace("-", "_").lower()


def lean_string(value):
    return json.dumps(value, ensure_ascii=False)


def semantic_timeline(node):
    """Project causal events in source order, independently of the archived turn values."""
    rounds = {"observe position": "position", "request prompt": "prompt", "answer reply": "reply",
              "propose requested_delta": "propose", "observe applied_delta": "applyMove"}
    terminals = {"publish selected_visit": "publish", "observe injected_position_after_search": "unblind",
                 "score visit_errors_microdegrees": "score"}
    events = []
    for line in node.lines:
        statement = line.strip().partition(" : ")[0]
        if statement in terminals:
            events.append("." + terminals[statement])
        else:
            label, _, number = statement.rpartition("_")
            if label in rounds and number.isdecimal():
                events.append("." + rounds[label] + " " + str(int(number)))
    return "[" + ", ".join(events) + "]"


def experiment_facts(node):
    # Bibliographic declarations do not execute a discovery step.
    metadata, ordered = [], []
    for line in node.lines:
        if " : " not in line or not line.startswith("  ") or re.match(r"  (?:cite call|request prompt|answer reply)_\d+ :", line):
            continue
        field = line.strip()
        if field.split(" :", 1)[0] in ("cite event_source", "cite input_record", "cite archived_run"):
            metadata.append(field)
        else:
            ordered.append(field)
    return [lean_string(s) for s in sorted(metadata) + ordered]


def alignment_proof(program, reference, cases):
    """Elaborate the submission and the independent study record as separate Lean terms."""
    code = []
    for prefix, document in (("submitted", program), ("archived", reference)):
        histories, details, fields = [], [], []
        metadata = [line.split(" ", 1) for line in document.header.splitlines()]
        scope = [f"({lean_string(k)}, {lean_string(json.loads(v))})" for k, v in sorted(metadata)]
        code.append(f"def {prefix}Scope : List (String × String) := [" + ", ".join(scope) + "]")
        for case in cases:
            key = field_id(case)
            node = document.nodes[key]
            name = lean_string(node.value(key, "Experiment"))
            calls = [m[1] for line in node.lines if (m := re.match(r"  cite call_([1-9][0-9]*) : Text = ", line))]
            if calls != [str(i) for i in range(1, len(calls)+1)]:
                raise ValueError(f"Nonconsecutive discovery turns in {key}")
            turns = []
            for i in calls:
                parts = [lean_string(node.value(f"{label}_{i}", "Text")) for label in ("call", "prompt", "reply")]
                turns.append("⟨" + ", ".join(parts) + "⟩")
            history = f"{prefix}_{key}_turns"
            code.append(f"def {history} : List SkyIntent.Turn := [\n  " + ",\n  ".join(turns) + "]")
            histories.append(f"({name}, {history})")
            # Preserve each remaining typed experiment field, including positions and applied moves.
            facts = experiment_facts(node)
            facts_id = f"{prefix}_{key}_details"
            code.append(f"def {facts_id} : List String := [\n  " + ",\n  ".join(facts) + "]")
            details.append(f"({name}, {facts_id})")
            if prefix == "archived":
                risks = node.value("visit_risks", "Integers")
                errors = node.value("visit_errors_microdegrees", "Integers")
                visit = node.value("selected_visit", "Count")
                fields.append(f"⟨{name}, {risks}, {errors}, {visit}⟩")
        code += [f"def {prefix}History : SkyIntent.Registry := [\n  " + ",\n  ".join(histories) + "]",
                 f"def {prefix}Details : List (String × List String) := [\n  " + ",\n  ".join(details) + "]"]
        if fields:
            code.append("def archivedFields : List Field := [\n  " + ",\n  ".join(fields) + "]")
    root = program.nodes[program.root]
    headline = lean_string(root.value(program.root, "Conclusion"))
    displayed, = [json.loads(line.removeprefix("  explain ")) for line in root.lines if line.startswith("  explain ")]
    support = []
    for kind, name in root.refs:
        if kind == "Experiment":
            support.append(".experiment " + lean_string(program.nodes[name].value(name, kind)))
        else:
            support.append(".theoremNode " + lean_string(name))
    coverage = program.nodes["coverage_selection"]
    coverage_fields = [program.nodes[target].value(target, kind) for kind, target in coverage.refs if kind == "Experiment"]
    arithmetic = program.nodes["angular_summary"]
    gloss, = [json.loads(line.removeprefix("  explain ")) for line in arithmetic.lines if line.startswith("  explain ")]
    timelines = []
    for case in cases:
        node = program.nodes[field_id(case)]
        timelines.append(f"({lean_string(case)}, {semantic_timeline(node)})")
    code += [
        "def registered : SkyIntent.Evidence := ⟨archivedScope, archivedHistory, archivedFields, archivedDetails⟩",
        "def humanIntent := SkyRefinement.intent registered",
        "def baseProgram : SkyIntent.Program := {",
        f"  scope := submittedScope, headline := {headline}, displayedHeadline := {lean_string(displayed)},",
        "  supports := [" + ", ".join(support) + "], fields := fields,",
        "  transcripts := submittedHistory, details := submittedDetails, initial := initial, published := published }",
        "theorem baseFulfills : SkyIntent.Fulfills registered baseProgram := by",
        "  exact {",
        "    science := localization, scope := rfl, rootClaim := by decide +kernel, displayed := rfl,",
        "    theoremLinks := by decide, experimentLinks := by decide, observations := rfl,",
        "    trace := rfl, stepDetails := rfl, rounds := by decide }",
        "def skyProgram : SkyRefinement.Program := {",
        "  toProgram := baseProgram,",
        f"  beforeSearch := {lean_string(root.value('before_search','Text'))},",
        f"  statisticOrder := {lean_string(arithmetic.value('statistic_order','Names'))},",
        f"  summaryExplanation := {lean_string(gloss)},",
        f"  coverageFields := {lean_string(coverage_fields)},",
        f"  summaryDependencies := {lean_string([target for _,target in arithmetic.refs])},",
        "  timelines := [\n    " + ",\n    ".join(timelines) + "] }",
        "set_option maxRecDepth 8192 in",
        "theorem aligned : SciIR.Aligned humanIntent skyProgram := by",
        "  apply SkyRefinement.aligned_of_refines",
        "  exact { base := baseFulfills, baseline := by decide +kernel, labels := rfl,",
        "          explanation := by decide +kernel, coverage := by decide, dependencies := rfl, timeline := rfl }",
        "theorem omittedHistory_is_not_aligned :",
        "    ¬ SciIR.Aligned humanIntent { skyProgram with transcripts := [] } := by",
        "  intro cert",
        "  have h : SkyRefinement.Refines registered { skyProgram with transcripts := [] } := cert.satisfies",
        "  have impossible : (0 : Nat) = 10 := congrArg List.length h.base.trace",
        "  exact (by decide : (0 : Nat) ≠ 10) impossible",
    ]
    return code


def check_lean(program, cases, target, scratch, reference, emit=None):
    required = program.closure(target)
    declarations = ["import SciIR.SkyRefinement", "open SciIR SciIR.LocalizationReport",
                    "namespace SkyEvidence"]
    ids = []
    for case in cases:
        key = field_id(case)
        if key not in required:
            continue
        node = program.nodes[key]
        name = json.dumps(node.value(key, "Experiment"))
        risks = node.value("visit_risks", "Integers")
        errors = node.value("visit_errors_microdegrees", "Integers")
        visit = node.value("selected_visit", "Count")
        ids.append(key)
        declarations += [f"def {key} : Field := ⟨{name}, {risks}, {errors}, {visit}⟩",
                         f"theorem {key}_selection : {key}.valid = true := by decide"]
    if "coverage_selection" in required:
        declared = program.nodes["coverage_selection"].value("registered_fields", "Names")
        declarations += [
            "def fields : List Field := [" + ", ".join(ids) + "]",
            "def names : List String := " + json.dumps(declared),
            "theorem coverage : fields.map Field.name = names ∧ names.Nodup ∧ names.length = 10 := by decide",
            "theorem selection : ∀ f ∈ fields, f.valid = true := by",
            "  apply List.all_eq_true.mp",
            "  simp [fields, " + ", ".join(k + "_selection" for k in ids) + "]"]
    if "angular_summary" in required:
        node = program.nodes["angular_summary"]
        for name, value, index in [("initial", "initial_millidegrees", "0"),
                                   ("published", "published_millidegrees", "f.selected")]:
            triple = ", ".join(map(str, node.value(value, "Integers")))
            declarations += [f"def {name} : Summary := ⟨{triple}⟩",
                             f"theorem {name}_accuracy : summarize (fields.map (fun f ↦ f.errors[{index}]!)) = {name} := by decide +kernel"]
    proof = ids[0] + "_selection"
    if target == "coverage_selection":
        proof = "selection"
    if target == "angular_summary":
        proof = "published_accuracy"
    if target == program.root:
        proof = "aligned"
        declarations += ["theorem localization : Report names fields initial published :=",
                         "  ⟨coverage, selection, initial_accuracy, published_accuracy⟩"]
        declarations.extend(alignment_proof(program, reference, cases))
        declarations.append("#print axioms omittedHistory_is_not_aligned")
    declarations += [f"#print axioms {proof}", "end SkyEvidence"]
    path = scratch / "SkyEvidence.lean"
    path.write_text("\n".join(declarations) + "\n", encoding="utf8")
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                            capture_output=True, text=True, encoding="utf8")
    result.check_returncode()
    print(result.stdout.strip())
    if emit is not None:
        emit.write_bytes(path.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", nargs="?", type=Path, default=REFERENCE)
    parser.add_argument("--emit-lean", type=Path, help="save the checked Lean proof")
    args = parser.parse_args()
    archived = REFERENCE.read_text(encoding="utf8")
    if hashlib.sha256(archived.encode("utf8")).hexdigest() != REFERENCE_SHA256:
        raise ValueError("The reference trace differs from the published benchmark.")
    reference = Program(archived)
    cases = reference.nodes["coverage_selection"].value("registered_fields", "Names")
    candidate = Program(args.candidate.read_text(encoding="utf8"))
    with TemporaryDirectory() as scratch:
        check_lean(candidate, cases, candidate.root, Path(scratch), reference, args.emit_lean)
    print(f"Verified alignment for {candidate.root} across {len(cases)} fields.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit((error.stdout or "") + (error.stderr or "") or str(error))
    except (ValueError, KeyError, OSError) as error:
        sys.exit(str(error))
