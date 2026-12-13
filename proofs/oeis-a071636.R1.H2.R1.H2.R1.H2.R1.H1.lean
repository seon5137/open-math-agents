import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1

-- Every case in the range is settled by one of the listed witnesses. interval_cases splits the range,
-- simp only turns the list into a disjunction, and the witnesses are tried in order until norm_num proves one.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k _ _
  refine (?_ : ∃ c ∈ [153, 99, 95, 47, 3, 90, 4, 8, 50, 74, 89, 208, 130, 62], _).elim fun c h => ⟨c, h.2⟩
  interval_cases k <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] <;>
    repeat (first | (left; norm_num; done) | right)
  all_goals norm_num
