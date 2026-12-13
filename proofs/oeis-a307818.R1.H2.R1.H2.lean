import OMAReductions.R_oeis_a307818_R1_H2_R1

-- Every case in the range is settled by one of the listed witnesses. interval_cases splits the range,
-- simp only turns the list into a disjunction, and the witnesses are tried in order until norm_num proves one.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a307818_R1_H2_R1.H2 := by
  intro k _ _
  refine (?_ : ∃ c ∈ [347, 349, 3, 5, 241, 7, 83, 79, 179, 17, 61, 127, 23, 281, 67, 59, 223, 71, 13, 149, 19, 47, 73, 53, 29, 31], _).elim fun c h => ⟨c, 2 * k - c, h.2⟩
  interval_cases k <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] <;>
    repeat (first | (left; norm_num; done) | right)
  all_goals norm_num
