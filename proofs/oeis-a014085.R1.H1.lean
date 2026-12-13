import OMAReductions.R_oeis_a014085_R1

-- Every n in the range has some listed offset c with n ^ 2 + c prime and c ≤ 2 * n;
-- norm_num checks each case after interval_cases (offset-list idea as in proofs/oeis-a143226.R1.H1.lean).
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a014085_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ c ∈ [1, 4, 7, 16, 25, 28, 34, 37, 49, 58, 88, 93, 142, 163, 232, 253, 277, 463, 652], _).elim fun c h => ⟨n ^ 2 + c, h.2⟩
  interval_cases n <;> norm_num
