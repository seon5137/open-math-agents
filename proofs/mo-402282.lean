import OMAStatements.S_mo_402282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  rintro n hn ⟨k, rfl⟩ x y
  have e : Even (4 * k) := ⟨2 * k, by ring⟩
  have n0 : 4 * k ≠ 0 := by omega
  have k0 : k ≠ 0 := by omega
  refine ⟨fun h => ?_, by rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> simp [e.neg_one_pow, n0]⟩
  rcases not_and_or.1 fun c : x ^ k ≠ 0 ∧ y ^ k ≠ 0 => fermatLastTheoremFor_iff_rat.1 fermatLastTheoremFour _ _ 1
    c.1 c.2 one_ne_zero (by rw [← pow_mul, ← pow_mul, mul_comm k, one_pow, h]) with h' | h' <;>
    simp_all [pow_eq_one_iff_of_ne_zero n0]
