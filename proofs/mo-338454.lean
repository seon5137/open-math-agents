import OMAStatements.S_mo_338454
import Mathlib


open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_338454.main := fun s hs => by
  have ha : (-s).re < 0 := by simp; linarith
  have hb : (-(s + 1)).re < 0 := by simp; linarith
  have : s ≠ 0 := fun h => by simp [h] at hs
  have : s + 1 ≠ 0 := fun h => by norm_num [add_eq_zero_iff_eq_neg.1 h] at hs
  simp_rw [mul_sub, mul_one, ← Complex.exp_add, show ∀ t : ℝ, -s * t + -t = -(s + 1) * t from fun t => by ring]
  rw [integral_sub (integrableOn_exp_mul_complex_Ioi ha 0) (integrableOn_exp_mul_complex_Ioi hb 0), integral_exp_mul_complex_Ioi ha 0,
    integral_exp_mul_complex_Ioi hb 0]
  field_simp
  simp
