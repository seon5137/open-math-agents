import OMAReductions.R_oeis_a077767_R1

-- Every n in the range has some listed offset c with n ^ 2 + c prime and c ≤ 2 * n;
-- norm_num checks each case after interval_cases (offset-list idea as in proofs/oeis-a143226.R1.H1.lean).
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a077767_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ c ∈ [1, 4, 5, 6, 7, 8, 22, 28, 37, 39, 58, 73, 88, 90, 187, 232, 253], _).elim fun c h => ⟨n ^ 2 + c, h.2⟩
  interval_cases n <;> norm_num
