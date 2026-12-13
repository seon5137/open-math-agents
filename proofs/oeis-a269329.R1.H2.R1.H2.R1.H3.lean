import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1

-- Every odd n in the range is settled by one of the listed witnesses p. interval_cases splits the range,
-- norm_num refutes the even cases, simp only turns the list into a disjunction, and the witnesses are
-- tried in order until norm_num proves one.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H3 := by
  intro n _ _ h
  refine (?_ : ∃ p ∈ [3191, 2377, 3, 5, 61, 2, 13, 29, 79, 53, 523, 7, 89, 31, 71, 67], _).elim fun p h => ⟨p, h.2⟩
  interval_cases n <;> norm_num at h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] <;>
    repeat (first | (left; norm_num; done) | right)
  all_goals norm_num
