import OMAStatements.S_mo_451450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451450.main := fun n => (Set.finite_Icc (fun _ _ => (-1 : ℤ)) fun _ _ => 1).subset
    fun (A : Matrix (Fin n) (Fin n) ℤ) ⟨hA, _⟩ => by
  have k i j : A i j * A i j ≤ 1 := (Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq
    (by simpa [Matrix.mul_apply] using congr_fun₂ hA i i)
  exact ⟨fun i j => show -1 ≤ A i j by nlinarith [k i j], fun i j => show A i j ≤ 1 by nlinarith [k i j]⟩
