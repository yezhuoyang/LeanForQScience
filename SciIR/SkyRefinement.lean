import SciIR.SkyIntent

/-! Source observations and discovery-trace ordering for the ten-field localization protocol. -/
namespace SciIR.SkyRefinement

open LocalizationReport

/-- Only events with a causal role enter the protocol trace. Round numbers start at one. -/
inductive Event where
  | position (visit : Nat)
  | prompt (round : Nat)
  | reply (round : Nat)
  | propose (round : Nat)
  | applyMove (round : Nat)
  | publish | unblind | score
  deriving DecidableEq, Repr

def publicPrefix : List Event :=
  [.position 0] ++ [1, 2, 3, 4].flatMap (fun n ↦
    [.prompt n, .reply n, .propose n, .applyMove n, .position n]) ++ [.publish]

def protocol : List Event := publicPrefix ++ [.unblind, .score]

/-- In the protocol, the first disclosure follows publication and all four proposals. -/
theorem publicPrefix_is_blind : Event.unblind ∉ publicPrefix ∧
    publicPrefix.getLast? = some .publish := by decide

/-- Inspectable semantic observations previously omitted from the elaborated program. -/
structure Program extends SkyIntent.Program where
  beforeSearch : String
  statisticOrder : List String
  summaryExplanation : String
  coverageFields : List String
  summaryDependencies : List String
  timelines : List (String × List Event)

def beforeSearchFor (s : Summary) : String :=
  "Starting-fit mean, median and worst errors were " ++ SkyIntent.summaryDegrees s ++ "."

def summaryExplanation : String :=
  "Score great-circle separation from the blinded injection after search. " ++
  "Round each error to a microdegree and report mean, midpoint median and maximum " ++
  "to the nearest millidegree. The summaries describe these ten fields."

structure Refines (registered : SkyIntent.Evidence) (p : Program) : Prop where
  base : SkyIntent.Fulfills registered p.toProgram
  baseline : p.beforeSearch = beforeSearchFor p.initial
  labels : p.statisticOrder = ["mean", "median", "maximum"]
  explanation : p.summaryExplanation = summaryExplanation
  coverage : p.coverageFields.length = registered.history.length ∧
    registered.history.all (fun row ↦ p.coverageFields.contains row.1) = true
  dependencies : p.summaryDependencies = ["coverage_selection"]
  timeline : p.timelines = (registered.history.map (fun row ↦ (row.1, protocol)))

def intent (registered : SkyIntent.Evidence) : Requirement Program := ⟨Refines registered, .proved⟩

theorem aligned_of_refines {e : SkyIntent.Evidence} {p : Program} (h : Refines e p) :
    Aligned (intent e) p := by
  let r : Result (intent e) := {
    witness := p
    claim := { name := "sky-refinement", text := "The discovery trace realizes the sky conclusion."
               stmt := Refines e p, premises := [], proof := fun _ ↦ h }
    meets := id
    permitted := rfl }
  exact r.aligned (by simp [r])

theorem trace_at_aligned_field {e : SkyIntent.Evidence} {p : Program}
    (h : Aligned (intent e) p) {name : String} {events : List Event}
    (field : (name, events) ∈ p.timelines) : events = publicPrefix ++ [.unblind, .score] := by
  have refines : Refines e p := h.satisfies
  rw [refines.timeline] at field
  obtain ⟨row, _, eq⟩ := List.mem_map.mp field
  exact (congrArg Prod.snd eq).symm

/-- A violation refutes alignment even if an external reference shares the same chronology bug. -/
theorem not_aligned_of_bad_trace {e : SkyIntent.Evidence} {p : Program}
    {name : String} {events : List Event} (field : (name, events) ∈ p.timelines)
    (bad : events ≠ protocol) : ¬ Aligned (intent e) p :=
  fun h ↦ bad (trace_at_aligned_field h field)

end SciIR.SkyRefinement
