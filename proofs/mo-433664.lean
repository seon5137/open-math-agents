import OMAStatements.S_mo_433664

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  simp only [one_div]
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · simpa using ((by fun_prop : Continuous fun t : ℝ => Real.pi * √(t * (1 - t))).tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using
      mul_pos Real.pi_pos (Real.sqrt_pos.2 (mul_pos ht.1 (by linarith [ht.2])))
