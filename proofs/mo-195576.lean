import OMAStatements.S_mo_195576

theorem OMA.solution : type_of% @OMA.S_mo_195576.main := fun h => by
  have k : Subgroup.center (GL (Fin 2) (ZMod 3)) ≤ Matrix.GeneralLinearGroup.det.ker := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply]
    revert a; decide
  have := Abelianization.commutator_subset_ker (QuotientGroup.lift _ _ k)
    (h ▸ Subgroup.mem_top (QuotientGroup.mk (⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩ : GL (Fin 2) (ZMod 3))))
  rw [MonoidHom.mem_ker, QuotientGroup.lift_mk, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply] at this
  revert this; decide
