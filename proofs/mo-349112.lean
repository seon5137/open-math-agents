import OMAStatements.S_mo_349112


theorem OMA.solution : type_of% @OMA.S_mo_349112.main := fun p k h => Polynomial.X_pow_dvd_iff.2 fun d hd => by
  have := h d (by omega)
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative] at this
  simpa [Nat.factorial_ne_zero] using this
