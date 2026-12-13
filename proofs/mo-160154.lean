import OMAStatements.S_mo_160154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_160154.main := fun n hn R _ _ => ⟨fun f => by
  let a : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨a⟩
  have := congr_fun₂ (f.injective (show f (.single a ⟨1, hn⟩ (1 : ℂ) * .single ⟨1, hn⟩ a 1) = f (.single ⟨1, hn⟩ a 1 * .single a ⟨1, hn⟩ 1) by rw [map_mul, map_mul, mul_comm])) a a
  simp [a] at this⟩
