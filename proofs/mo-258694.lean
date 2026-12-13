import OMAStatements.S_mo_258694
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_258694.main := fun ⟨p, hp, h1, h2⟩ => by
  have : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 40), ← Real.rpow_mul (by norm_num)]
    norm_num
  have : 113 < p := by exact_mod_cast (by linarith : (113 : ℝ) < p)
  have : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
