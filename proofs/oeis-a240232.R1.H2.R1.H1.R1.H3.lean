import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1

-- Every p in the range that meets the side conditions is settled by some listed witness;
-- interval_cases splits the range and norm_num refutes the side conditions or checks the witnesses.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H1_R1.H3 := by
  intro p _ _ h h'
  refine (?_ : ∃ k ∈ [6, 10, 60, 66, 78, 96, 120, 156, 162, 166, 168, 300, 312, 330, 336, 360, 372, 390], _).elim fun k h => ⟨k, h.2⟩
  interval_cases p <;> norm_num at h' <;> norm_num at h <;> norm_num
