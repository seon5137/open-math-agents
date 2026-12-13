import OMAStatements.S_mo_428554

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := fun n => by
  rw [intervalIntegral.integral_congr_ae (g := fun x => ∑ k ∈ Finset.range n, x ^ k)
    ((MeasureTheory.volume.ae_ne 1).mono fun x h _ => by rw [geom_sum_eq h, ← neg_div_neg_eq, neg_sub, neg_sub]),
    intervalIntegral.integral_finsetSum fun k _ => (continuous_pow k).intervalIntegrable _ _]
  induction n with
  | zero => simp
  | succ n ih => simp_all [Finset.sum_range_succ, Finset.sum_Icc_succ_top]
