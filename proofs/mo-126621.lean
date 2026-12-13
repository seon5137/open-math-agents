import OMAStatements.S_mo_126621
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_126621.main := fun m n _ => ⟨fun i j => (i : ℚ) ^ (j : ℕ), fun rows he => by
  obtain ⟨i, j, e, hne⟩ := Matrix.det_vandermonde_eq_zero_iff.1 he
  exact hne (rows.injective (Fin.ext (by exact_mod_cast e)))⟩
