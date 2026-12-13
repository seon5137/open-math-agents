import OMAStatements.S_mo_202174
import Mathlib


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202174.main) := fun h => by
  have := h 0
  rw [tsum_eq_single 0 fun n hn => by simp [zero_pow hn]] at this
  simp at this
  field_simp at this
  linarith [Real.pi_pos]
