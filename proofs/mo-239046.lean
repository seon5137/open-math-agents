import OMAStatements.S_mo_239046

open Filter Real in
theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (f := fun r => r / 4) (g := fun r => cosh (r / 2))
    (fun r => by simp only [cosh_eq]; linarith [exp_pos (-(r / 2)), add_one_le_exp (r / 2)]) (tendsto_id.atTop_div_const four_pos))).pow 4
  rw [zero_pow four_ne_zero] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  simp only [Function.comp, show sinh r = 2 * sinh (r / 2) * cosh (r / 2) by rw [← sinh_two_mul]; ring_nf,
    div_mul_cancel_left₀ (mul_pos two_pos (sinh_pos_iff.2 (half_pos hr))).ne']
