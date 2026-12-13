import OMAStatements.S_mo_364034
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_364034.main := fun O v P a b c hv => by
  simp only [dist_eq_norm, show ∀ a : ℝ, P - (O + a • v) = P - O - a • v from fun a => by abel, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
  ring
