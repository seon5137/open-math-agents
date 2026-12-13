import OMAStatements.S_mo_301754
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_301754.main := fun a g f w ha => by
  split_ifs with h <;> rcases le_total 0 (g + w) with h' | h' <;>
    simp only [max_eq_left, max_eq_right, h', eq_div_iff (by linarith : 0 < 1 + a).ne'] <;> constructor <;> intro <;> nlinarith
