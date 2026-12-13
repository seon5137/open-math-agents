import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1

-- Every case in the range is settled by one of the listed witnesses. interval_cases splits the range,
-- simp only turns the list into a disjunction, and the witnesses are tried in order until norm_num proves one.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1.H2 := by
  intro n _ _ h
  refine (?_ : ∃ c ∈ [2478, 2720, 114, 74, 810, 68, 6, 20, 564, 14, 48, 230, 98, 90, 54, 8, 194, 30, 18, 44, 380, 798], _).elim fun c h => ⟨c, h.2⟩
  interval_cases n <;> norm_num at h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] <;>
    repeat (first | (left; norm_num; done) | right)
  all_goals norm_num
