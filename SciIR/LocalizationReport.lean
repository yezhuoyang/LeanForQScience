import Std

/-! Finite evidence for a localization report. Errors are supplied in microdegrees.
The two summaries in a report refer to the initial fit and the risk-selected visit. -/
namespace SciIR.LocalizationReport

structure Field where
  name : String
  risks : List Int
  errors : List Nat
  selected : Nat
  deriving Repr

/-- Repeated minimum risks select the earliest visit. -/
def Field.valid (f : Field) : Bool :=
  f.risks.length == 5 && f.errors.length == 5 &&
    (List.range f.risks.length).minOn? (fun i ↦ f.risks[i]!) == some f.selected

structure Summary where
  mean : Nat
  median : Nat
  worst : Nat
  deriving DecidableEq, Repr

/-- Round a ratio of microdegrees to the nearest millidegree, with ties rounded up. -/
def milli (total count : Nat) : Nat := (total + 500 * count) / (1000 * count)

/-- An observed value occupies rank i when its block of ties contains i (zero-based). -/
def atRank (xs : List Nat) (i : Nat) : Nat :=
  (xs.find? (fun x ↦ xs.countP (· < x) ≤ i && i < xs.countP (· ≤ x))).getD 0

def summarize (errors : List Nat) : Summary :=
  let n := errors.length
  let middle := atRank errors ((n - 1) / 2) + atRank errors (n / 2)
  ⟨milli errors.sum n, milli middle 2, milli (errors.foldl max 0) 1⟩

/-- A root needs proofs about the very fields from which its two summaries are computed. -/
structure Report (expected : List String) (fields : List Field) (initial published : Summary) : Prop
    where
  coverage : fields.map Field.name = expected ∧ expected.Nodup ∧ expected.length = 10
  selection : ∀ f ∈ fields, f.valid = true
  initialAccuracy : summarize (fields.map (fun f ↦ f.errors[0]!)) = initial
  publishedAccuracy : summarize (fields.map (fun f ↦ f.errors[f.selected]!)) = published

end SciIR.LocalizationReport
