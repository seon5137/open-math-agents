import OMAReductions.R_oeis_a307818_R1_H2_R1

-- Every case in the range is settled by one of the listed witnesses. interval_cases splits the range,
-- simp only turns the list into a disjunction, and the witnesses are tried in order until norm_num proves one.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a307818_R1_H2_R1.H1 := by
  intro k _ _
  refine (?_ : ∃ c ∈ [167, 19, 3, 5, 7, 11, 13, 61, 29, 67, 23, 31, 47, 79, 59, 73, 71, 37, 101, 313, 233, 283, 97, 43, 89, 229], _).elim fun c h => ⟨c, 2 * k - c, h.2⟩
  interval_cases k <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] <;>
    repeat (first | (left; norm_num; done) | right)
  all_goals norm_num
