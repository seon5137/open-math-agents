import OMAStatements.S_mo_34741

theorem OMA.solution : type_of% @OMA.S_mo_34741.main := fun h => by
  simpa [TopologicalSpace.Opens.coe_compl_eq_interior_compl, Set.ext_iff, Set.Iio_inter_Ioi] using
    SetLike.ext'_iff.1 (h (TopologicalSpace.Opens ℝ) ⟨_, isOpen_Iio (a := 0)⟩ ⟨_, isOpen_Ioi (a := 0)⟩)
