import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1

-- Every case in the range is settled by one of the listed witnesses. interval_cases splits the range,
-- simp only turns the list into a disjunction, and the witnesses are tried in order until norm_num proves one.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a059998_R2_H2_R1_H2_R1.H1 := by
  intro n _ _ _
  refine (?_ : ∃ c ∈ [443, 631, 3, 19, 1637, 5, 457, 11, 13, 17, 571, 37, 89, 7, 29, 61, 83, 311, 619], _).elim fun c h => ⟨2 + n % 2, c, n - (2 + n % 2) - c, h.2⟩
  interval_cases n <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] <;>
    repeat (first | (left; norm_num; done) | right)
  all_goals norm_num
