import OMAStatements.S_mo_135887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135887.main := ⟨1 / 3, 1 / 4, by norm_num, fun p k => by
  have h : (1 : ℤ) ≤ |2 ^ k - 3 * p| := Int.one_le_abs fun h =>
    absurd (Int.prime_three.dvd_of_dvd_pow (⟨p, by linarith⟩ : (3 : ℤ) ∣ 2 ^ k)) (by decide)
  have h' : (1 : ℝ) ≤ |2 ^ k - 3 * (p : ℝ)| := by exact_mod_cast h
  rw [show (1 / 3 : ℝ) - p / 2 ^ k = (2 ^ k - 3 * p) / (3 * 2 ^ k) by field_simp, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 3 * 2 ^ k), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]⟩
