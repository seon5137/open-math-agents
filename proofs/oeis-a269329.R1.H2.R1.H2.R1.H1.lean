import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1

-- Every n in the range is settled by some listed witness p; interval_cases splits the range,
-- the cases outside the side condition are refuted, and norm_num checks the listed witnesses.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ h
  refine (?_ : ∃ p ∈ [2, 3, 5, 11, 13, 17, 19, 31, 53, 61, 67, 79, 191], _).elim fun p h => ⟨p, h.2⟩
  interval_cases n <;> first | exact absurd h (by decide) | norm_num
