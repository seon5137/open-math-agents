import OMAStatements.S_mo_332314


theorem OMA.solution : type_of% @OMA.S_mo_332314.main := fun ι _ s g y hy hg => by
  rw [Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with h
  · rw [Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ (hg i hi), one_mul]; exact h
  · exact Nat.cast_zero.trans_le (mul_nonneg hy (inv_nonneg.2 (hg i hi).le))
