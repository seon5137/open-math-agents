import OMAStatements.S_mo_345034


theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  obtain ⟨i⟩ := b.index_nonempty
  let e := (QuotientAddGroup.quotientKerEquivOfSurjective (b.coord i).toAddMonoidHom fun q => ⟨q • b i, by simp⟩).toEquiv
  exact ⟨_, e.countable_iff.2 inferInstance, e.infinite_iff.2 inferInstance⟩
