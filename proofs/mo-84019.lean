import OMAStatements.S_mo_84019

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := fun x hx y =>
  ⟨by rintro rfl; exact ⟨Real.arcosh_nonneg hx, Real.cosh_arcosh hx⟩, fun ⟨h, e⟩ => by rw [← e]; exact (Real.arcosh_cosh h).symm⟩
