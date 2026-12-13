import OMAReductions.R_oeis_a088018_R1_H2_R1_H2_R1

-- One twin prime pair serves the whole range: 10007 and 10009 are prime, and n ≤ 10007, 10009 ≤ 2 * n
-- hold for every 7000 < n ≤ 10000.
theorem OMA.solution : OMA.R_oeis_a088018_R1_H2_R1_H2_R1.H3 :=
  fun n _ _ => ⟨10007, by omega, by omega, by norm_num, by norm_num⟩
