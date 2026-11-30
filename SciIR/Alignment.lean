import SciIR.Result

namespace SciIR

/-- The supplied program has a result for the given requirement, with all premises discharged. -/
def Aligned {α : Type} (intent : Requirement α) (program : α) : Prop :=
  ∃ r : Result intent, r.witness = program ∧ ∀ a ∈ r.claim.premises, a.stmt

theorem Result.aligned {α : Type} {intent : Requirement α} (r : Result intent)
    (h : ∀ a ∈ r.claim.premises, a.stmt) : Aligned intent r.witness :=
  ⟨r, rfl, h⟩

theorem Aligned.satisfies {α : Type} {intent : Requirement α} {program : α}
    (h : Aligned intent program) : intent.satisfies program := by
  obtain ⟨r, rfl, premises⟩ := h
  exact r.sound premises

end SciIR
