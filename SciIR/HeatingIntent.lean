import SciIR.Alignment
import SciIR.Heating

/-! Method-sensitive intent for the scientist's request to give measured delays equal weight. -/
namespace SciIR.HeatingIntent

open Heating

/-- Positive multiplicities specify the contribution of each delay, up to a common scale. -/
def uniform : List Nat → Bool
  | [] => false
  | w :: ws => w > 0 && ws.all (· == w)

/-- Weighted least squares with a free intercept, in quanta per second.
The pairwise expression cancels the intercept without rounding the measured occupations. -/
def run (fits : List Fit) (weights : List Nat) : Rat := Id.run do
  let mut numerator : Rat := 0
  let mut denominator : Rat := 0
  let rows := fits.zip weights
  for (a, wa) in rows do
    for (b, wb) in rows do
      let dx : Rat := (a.delayUs : Rat) - (b.delayUs : Rat)
      let w : Rat := (wa * wb : Nat)
      numerator := numerator + w * dx * (a.occupation - b.occupation)
      denominator := denominator + w * dx * dx
  return 1000000 * numerator / denominator

def intent (fits : List Fit) : Requirement (List Nat) where
  satisfies ws := ws.length = fits.length ∧ uniform ws = true ∧ run fits ws = (moments fits).rate
  accept := .proved

theorem unequal_is_not_aligned {fits : List Fit} {ws : List Nat} (h : uniform ws = false) :
    ¬ Aligned (intent fits) ws := by
  intro cert
  have ok := cert.satisfies.2.1
  simp [h] at ok

def collision (fits : List Fit) (ws : List Nat) : Bool :=
  ws.length == fits.length && ws.all (· > 0) && !uniform ws && run fits ws == (moments fits).rate

/-- Each counterexample has a correct numerical answer and a proof of method misalignment. -/
theorem collision_spec {fits : List Fit} {ws : List Nat} (h : collision fits ws = true) :
    run fits ws = (moments fits).rate ∧ ¬ Aligned (intent fits) ws := by
  simp only [collision, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨h.2, unequal_is_not_aligned h.1.2⟩

theorem aligned_of_uniform {fits : List Fit} {ws : List Nat}
    (h : (intent fits).satisfies ws) : Aligned (intent fits) ws := by
  let r : Result (intent fits) := {
    witness := ws
    claim := { name := "equal-delay-slope", text := "The slope uses equal weights on every delay."
               stmt := (intent fits).satisfies ws, premises := [], proof := fun _ ↦ h }
    meets := id
    permitted := rfl }
  exact r.aligned (by simp [r])

end SciIR.HeatingIntent
