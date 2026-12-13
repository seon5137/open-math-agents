import OMAStatements.S_mo_385098

theorem OMA.solution : type_of% @OMA.S_mo_385098.main :=
  ⟨fun z hz => pow_pos (norm_pos_iff.2 fun h => by simp [eq_neg_of_add_eq_zero_right h] at hz) 2, fun ε hε =>
    ⟨(min 1 ε / 2 - 1 : ℝ), by
      have := min_le_left 1 ε; have := min_le_right 1 ε; have := lt_min one_pos hε
      constructor
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
      · rw [show (1 : ℂ) + ↑(min 1 ε / 2 - 1 : ℝ) = ↑(min 1 ε / 2 : ℝ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith⟩⟩
