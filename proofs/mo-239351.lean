import OMAStatements.S_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := fun q h0 h1 => by
  have hle n : q ^ ((n + 1) ^ 2) ≤ q * q ^ n := by rw [← pow_succ']; exact pow_le_pow_of_le_one h0 h1.le (by nlinarith)
  have hs := (summable_geometric_of_lt_one h0 h1).mul_left q
  have := Summable.of_nonneg_of_le (fun n => pow_nonneg h0 _) hle hs
  exact ⟨this, (this.tsum_le_tsum hle hs).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv])⟩
