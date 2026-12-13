import OMAStatements.S_mo_84076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84076.main := fun n => by
  have : {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0} = (Fintype.piFinset fun _ : Fin n => ({0, 1} : Finset ℝ) : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i ^ 2 - x i), Finset.mem_univ, true_imp_iff]
    refine forall_congr' fun i => ⟨fun h => ?_, by rintro (h | h) <;> simp [h]⟩
    have : x i * (x i - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> linarith
  rw [this, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp
