import SciIR.Basic

/-! # Witnesses for scientist-defined deliverables -/

namespace SciIR

/-- A deliverable fixes a type of witness, its required property and its allowed support. -/
structure Requirement (α : Type) where
  satisfies : α → Prop
  accept : Grade

/-- A closed result includes a witness and connects its claim to the original requirement. -/
structure Result {α : Type} (q : Requirement α) where
  witness : α
  claim : Claim
  meets : claim.stmt → q.satisfies witness
  permitted : claim.grade ≤ q.accept

/-- A closed result actually supplies a satisfactory witness if its listed premises hold. -/
theorem Result.sound {α : Type} {q : Requirement α} (r : Result q)
    (h : ∀ a ∈ r.claim.premises, a.stmt) : q.satisfies r.witness :=
  r.meets (r.claim.holds h)

end SciIR
