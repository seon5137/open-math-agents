import OMAStatements.S_mo_312627


theorem OMA.solution : type_of% @OMA.S_mo_312627.main := fun {K} _ => by
  simp only [← map_pow, ← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨fun h => by simpa using Polynomial.natDegree_le_of_dvd h (pow_ne_zero 2 Polynomial.X_ne_zero), 1, by ring⟩
