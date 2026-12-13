import OMAReductions.R_oeis_a078496_R1_H2_R1

-- Every n in the range is settled by some listed witness p; interval_cases splits the range,
-- norm_num refutes the side condition or checks the listed witnesses.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a078496_R1_H2_R1.H3 := by
  intro n _ _ h
  refine (?_ : ∃ p ∈ [3, 5, 11, 17, 29, 31, 41, 43, 67, 79, 83, 97, 109, 331, 521], _).elim fun p h => ⟨p, h.2⟩
  interval_cases n <;> norm_num at h <;> norm_num
