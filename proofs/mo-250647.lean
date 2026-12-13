import OMAStatements.S_mo_250647

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have h1 (x : ℝ) : (∫ y in (0:ℝ)..1, (x - y)^2) = x^2 - x + 1/3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => t^2) x, integral_pow]; ring
  norm_num [h1, integral_pow]
