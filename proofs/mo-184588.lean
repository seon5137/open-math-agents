import OMAStatements.S_mo_184588


theorem OMA.solution : type_of% @OMA.S_mo_184588.main := fun E _ _ x ε hε => by
  have := mul_nonneg hε.le (norm_nonneg x)
  refine ⟨ε / 2 / (ε * ‖x‖ + 1), by positivity, (div_le_self (by positivity) (by linarith)).trans_lt (half_lt_self hε), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith
