import OMAReductions.R_oeis_a088018_R1_H2_R1_H2_R1

-- One twin prime pair serves the whole range: 7127 and 7129 are prime, and n ≤ 7127, 7129 ≤ 2 * n
-- hold for every 4000 < n ≤ 7000.
theorem OMA.solution : OMA.R_oeis_a088018_R1_H2_R1_H2_R1.H2 :=
  fun n _ _ => ⟨7127, by omega, by omega, by norm_num, by norm_num⟩
