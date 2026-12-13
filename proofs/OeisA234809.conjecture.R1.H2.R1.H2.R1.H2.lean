import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H2_R1

-- For every odd n in the range, n - 2 is prime or one of the listed r works. interval_cases splits the range,
-- norm_num refutes the even n, simp only turns the list into a disjunction, and the cases are tried in order
-- until norm_num proves one.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro n _ _ h
  suffices (n-2).Prime ∨ ∃ r ∈ [467, 1789, 1733, 13, 1499, 19, 1847, 1627, 1373, 523, 1559, 137, 1777, 73, 809, 53, 643, 647, 173, 409, 29, 283],
      r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime from this.imp id fun ⟨r, _, h⟩ => ⟨r, h⟩
  interval_cases n <;> norm_num at h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] <;>
    repeat (first | (left; norm_num; done) | right)
  all_goals norm_num
