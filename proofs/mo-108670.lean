import OMAStatements.S_mo_108670

open OMA.S_mo_108670

theorem OMA.solution : type_of% @OMA.S_mo_108670.main := by
  intro A B _ _ _ _ F _ K L f _ h
  obtain ⟨e, rfl⟩ : HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ) f := by
    rcases h with ⟨_, _⟩ | ⟨_, _⟩
    exacts [(CochainComplex.IsKInjective.quasiIso_iff f).1 inferInstance, (CochainComplex.IsKProjective.quasiIso_iff f).1 inferInstance]
  exact homotopyEquivalences_le_quasiIso B (ComplexShape.up ℤ) _ ⟨F.mapHomotopyEquiv e, rfl⟩
