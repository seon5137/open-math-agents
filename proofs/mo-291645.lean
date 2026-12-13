import OMAStatements.S_mo_291645

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := fun R _ a b c h1 h2 h3 h4 => by
  have e : a * (a + b) = a * a := by rw [mul_add, h1, add_zero]
  have f : (a + b) * a = a * a := by rw [add_mul, h2, add_zero]
  have g : c * a = a * c := by
    rw [← mul_one (c * a), ← h3, ← mul_assoc, mul_assoc c, e, ← f, ← mul_assoc, h4, one_mul]
  rw [mul_assoc, g, ← mul_assoc, ← e, mul_assoc, h3, mul_one]
