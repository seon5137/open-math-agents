import OMAStatements.S_mo_268138


theorem OMA.solution : type_of% @OMA.S_mo_268138.main := fun a h0 hrec =>
  have key n : a n = (Nat.centralBinom n : ℚ) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hrec, ih, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      have := congrArg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ n)
      push_cast at this
      linear_combination -this
  ⟨key, fun n => ⟨Nat.centralBinom n, by rw [key]; norm_cast⟩⟩
