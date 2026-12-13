import OMAReductions.R_oeis_a078611_R2_H1_R1

-- Every p in the range that meets the side conditions is settled by some listed witness;
-- interval_cases splits the range and norm_num refutes the side conditions or checks the witnesses.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a078611_R2_H1_R1.H2 := by
  intro p _ _ h h' _
  refine (?_ : ∃ k ∈ [78, 90, 210, 240, 600, 630, 690, 798, 840, 990], _).elim fun k h => ⟨k, h.2⟩
  interval_cases p <;> norm_num at h <;> norm_num at h' <;> norm_num
