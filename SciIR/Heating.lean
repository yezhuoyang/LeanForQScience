import SciIR.Result
import Init.Data.Rat.Lemmas

/-! # Checking a heating-rate report against its fitted observations

All arithmetic below is exact on the submitted decimal values. The fitted occupations and
standard errors are inputs from an empirical analysis. The certificate concerns their reporting.
-/

namespace SciIR.Heating

/-- One central fit and its covariance-derived standard error, keyed by delay in microseconds. -/
structure Fit where
  delayUs : Nat
  occupation : Rat
  standardError : Rat

/-- The scientist fixes the delays, output order, and absolute reporting tolerances. -/
structure Contract where
  delaysUs : List Nat
  occupationTolerance : Rat
  rateTolerance : Rat

/-- The public numerical result, in occupations followed by quanta per second. -/
structure Report where
  occupations : List Rat
  ratePerSecond : Rat

/-- Sufficient statistics for unweighted linear regression with a free intercept. -/
structure Moments where
  n : Nat := 0
  x : Rat := 0
  y : Rat := 0
  xx : Rat := 0
  xy : Rat := 0

/-- Accumulate the regression in one pass, with a delay measured in microseconds. -/
def moments (fits : List Fit) : Moments :=
  fits.foldl (fun m f ↦
    let x : Rat := f.delayUs
    ⟨m.n + 1, m.x + x, m.y + f.occupation, m.xx + x*x, m.xy + x*f.occupation⟩) {}

def Moments.spread (m : Moments) : Rat := m.n * m.xx - m.x * m.x

def Moments.crossSum (m : Moments) : Rat := m.n * m.xy - m.x * m.y

/-- Convert the slope per microsecond to the requested slope per second. -/
def Moments.rate (m : Moments) : Rat := (1000000 * m.crossSum) / m.spread

/-- The estimated rate satisfies the centered slope equation on a nondegenerate design. -/
theorem rate_normal_equation (m : Moments) (h : m.spread ≠ 0) :
    m.rate * m.spread = 1000000 * m.crossSum := Rat.div_mul_cancel h

def within (a b tolerance : Rat) : Bool := b - tolerance ≤ a && a ≤ b + tolerance

/-- First unmet reporting obligation. A rejected submission can be revised and replayed. -/
private def evidenceIssue (c : Contract) (fits : List Fit) (r : Report) : Option String := Id.run do
  if c.occupationTolerance < 0 || c.rateTolerance < 0 then
    return some "invalid negative tolerance"
  if fits.map (·.delayUs) != c.delaysUs then
    return some "supply one fitted observation per contracted delay, in order"
  if fits.any (fun f ↦ f.occupation < 0 || f.standardError < 0) then
    return some "occupations and covariance standard errors must be nonnegative"
  if fits.length != r.occupations.length then
    return some "report one occupation per fit"
  if !(fits.zip r.occupations).all (fun (f, y) ↦ within y f.occupation c.occupationTolerance) then
    return some "reported occupations disagree with the fit evidence"
  let m := moments fits
  if m.spread ≤ 0 then return some "at least two distinct delays are required"
  return none

def issue (c : Contract) (fits : List Fit) (r : Report) : Option String :=
  match evidenceIssue c fits r with
  | some reason => some reason
  | none =>
    if within r.ratePerSecond (moments fits).rate c.rateTolerance then none
    else some "reported rate disagrees with the unweighted slope in quanta per second"

/-- Every accepted report is within the contract tolerance of the exact rate on its fits. -/
theorem accepted_rate {c : Contract} {fs : List Fit} {r : Report} (h : issue c fs r = none) :
    within r.ratePerSecond (moments fs).rate c.rateTolerance = true := by
  cases e : evidenceIssue c fs r with
  | some why => simp [issue, e] at h
  | none =>
    cases v : within r.ratePerSecond (moments fs).rate c.rateTolerance <;>
      simp_all [issue]

/-- The proved SciIR claim describes the numerical relation on supplied evidence. -/
def reportClaim (c : Contract) (fs : List Fit) (r : Report) (h : issue c fs r = none) : Claim where
  name := "heating-rate-arithmetic"
  stmt := within r.ratePerSecond (moments fs).rate c.rateTolerance = true
  text := "The reported rate agrees with the unweighted slope of the supplied fit values."
  premises := []
  proof := fun _ ↦ accepted_rate h

/-- The scientist's arithmetic target is fixed before a candidate rate is supplied. -/
def rateRequirement (c : Contract) (fs : List Fit) : Requirement Rat where
  satisfies := fun rate ↦ within rate (moments fs).rate c.rateTolerance = true
  accept := .proved

/-- Export a rate as the witnessed solution to the numerical obligation. -/
def result (c : Contract) (fs : List Fit) (r : Report) (h : issue c fs r = none) :
    Result (rateRequirement c fs) where
  witness := r.ratePerSecond
  claim := reportClaim c fs r h
  meets := id
  permitted := rfl

end SciIR.Heating
