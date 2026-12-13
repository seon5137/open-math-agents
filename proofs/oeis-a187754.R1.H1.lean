import OMAReductions.R_oeis_a187754_R1

open OMA.S_oeis_a187754

-- Every Tw p in the range is q + r + s with (r, s) one of the listed pairs and q = p - r - s.
-- interval_cases splits the range, norm_num refutes the p that are not Tw, simp only turns the list into a
-- disjunction, and the pairs are tried in order until norm_num proves one.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a187754_R1.H1 := by
  intro p _ h _
  suffices ∃ x ∈ [(17, 13), (107, 103), (7, 5), (227, 193), (29, 19), (41, 31), (61, 59), (137, 61), (3, 3)],
      Tw (p - x.1 - x.2) ∧ Tw x.1 ∧ Tw x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ p - x.1 - x.2 ∧ x.1 + x.2 ≤ p by
    obtain ⟨x, -, h1, h2, h3, h4, h5, h6⟩ := this
    exact ⟨_, _, _, h1, h2, h3, h4, h5, by omega⟩
  interval_cases p <;> norm_num [Tw] at h <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left] <;>
    repeat (first | (left; norm_num [Tw]; done) | right)
  all_goals norm_num [Tw]
