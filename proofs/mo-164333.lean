import OMAStatements.S_mo_164333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := fun f hf h3 x => by
  have hm y : f y = y * f 1 := congrFun (PadicInt.denseRange_intCast.equalizer (g := fun y => f y) (h := (· * f 1)) hf (by fun_prop)
    (funext fun n => by simpa [zsmul_eq_mul] using map_zsmul f n 1)) y
  have h := h3 1
  rw [hm (f (f 1)), hm (f 1)] at h
  rcases mul_eq_zero.1 (by linear_combination h : (f 1 - 1) * (f 1 * f 1 + f 1 + 1) = 0) with h0 | h0
  · rw [hm, sub_eq_zero.1 h0, mul_one]
  · exfalso
    have := congrArg (PadicInt.toZMod (p := 2)) h0
    simp only [map_add, map_mul, map_one, map_zero] at this
    generalize PadicInt.toZMod (f 1) = v at this
    revert v
    decide
