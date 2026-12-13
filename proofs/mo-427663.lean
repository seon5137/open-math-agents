import OMAStatements.S_mo_427663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427663.main := fun a h n => by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 := (hasSum_nat_add_iff' 1).2 (h k)
    simp at h1
    rw [show (fun m => a (m + 1 + k + 1)) = fun m => a (m + (k + 1) + 1) by ext; ring_nf] at h1
    rw [pow_succ, ← div_div, ← ih]
    linear_combination -(h1.unique (h (k + 1))) / 2
