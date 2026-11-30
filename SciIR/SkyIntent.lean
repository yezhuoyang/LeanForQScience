import SciIR.Alignment
import SciIR.LocalizationReport

/-! An independently stated reading of the scientist's request for the sky report.
The experiment registry is an input from the original study. -/
namespace SciIR.SkyIntent

open LocalizationReport

structure Turn where
  source : String
  prompt : String
  reply : String
  deriving DecidableEq

abbrev Registry := List (String × List Turn)

/-- Independent inputs from the field registry, scientific scores and archived trajectories. -/
structure Evidence where
  scope : List (String × String)
  history : Registry
  fields : List Field
  details : List (String × List String)

inductive Support where
  | theoremNode (name : String)
  | experiment (field : String)
  deriving DecidableEq

/-- The typed contents relevant to this intent, read from the submitted SciIR source. -/
structure Program where
  scope : List (String × String)
  headline : String
  displayedHeadline : String
  supports : List Support
  fields : List Field
  transcripts : Registry
  details : List (String × List String)
  initial : Summary
  published : Summary

private def degrees (n : Nat) : String :=
  let digits := toString (n % 1000)
  toString (n / 1000) ++ "." ++ String.ofList (List.replicate (3 - digits.length) '0') ++
    digits ++ "°"

def summaryDegrees (s : Summary) : String :=
  degrees s.mean ++ ", " ++ degrees s.median ++ ", " ++ degrees s.worst

/-- The one-sentence rendering used by this report, with its numerical claims bound to the data. -/
def headlineFor (s : Summary) : String :=
  "Across ten injected sources, the selected positions had mean, median and worst " ++
    "angular errors of " ++ summaryDegrees s ++
    ", respectively, supported by two theorems and ten field experiments."

/-- The obligations are fixed independently of the submitted program. -/
structure Fulfills (registered : Evidence) (p : Program) : Prop where
  science : Report (registered.history.map Prod.fst) p.fields p.initial p.published
  scope : p.scope = registered.scope
  rootClaim : p.headline = headlineFor p.published
  displayed : p.displayedHeadline = p.headline
  theoremLinks : Support.theoremNode "coverage_selection" ∈ p.supports ∧
    Support.theoremNode "angular_summary" ∈ p.supports
  experimentLinks : registered.history.all (fun e ↦ p.supports.contains (.experiment e.1)) = true
  observations : p.fields = registered.fields
  trace : p.transcripts = registered.history
  stepDetails : p.details = registered.details
  rounds : p.transcripts.all (fun e ↦ e.2.length == 4) = true

def intent (registered : Evidence) : Requirement Program := ⟨Fulfills registered, .proved⟩

theorem aligned_of_fulfills {registered : Evidence} {p : Program} (h : Fulfills registered p) :
    Aligned (intent registered) p := by
  let r : Result (intent registered) := {
    witness := p
    claim := { name := "sky-intent", text := "The sky program meets the recorded obligations."
               stmt := Fulfills registered p, premises := [], proof := fun _ ↦ h }
    meets := id
    permitted := rfl }
  exact r.aligned (by simp [r])

/-- Correct arithmetic alone cannot discharge an obligation to expose a missing discovery record. -/
theorem not_aligned_of_trace_mismatch {registered : Evidence} {p : Program}
    (h : p.transcripts ≠ registered.history) : ¬ Aligned (intent registered) p :=
  fun certificate ↦ h (show Fulfills registered p from certificate.satisfies).trace

end SciIR.SkyIntent
