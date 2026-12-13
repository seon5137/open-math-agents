import OMAStatements.S_mo_389425
import Mathlib


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389425.main) := fun h => by
  obtain ⟨n, f, g, hfg⟩ := h fun p => if p.1 = p.2 then 1 else 0
  have e : (Matrix.of fun (x : Fin (n + 1)) k => f k x) * Matrix.of (fun k (y : Fin (n + 1)) => g k y) = 1 := by
    ext x y; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.val_inj] using (hfg x y).symm
  have := (Matrix.rank_mul_le_right (Matrix.of fun (x : Fin (n + 1)) k => f k x) _).trans (Matrix.rank_le_height (Matrix.of fun k (y : Fin (n + 1)) => g k y))
  rw [e, Matrix.rank_one] at this
  simp at this
