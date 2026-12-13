import OMAStatements.S_mo_45096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_45096.main := fun n hn => by
  rw [show (∃ m, n.factorial + 1 = m ^ 2) ↔ Nat.sqrt (n.factorial + 1) ^ 2 = n.factorial + 1 from
    ⟨fun ⟨m, h⟩ => by rw [h, Nat.sqrt_eq'], fun h => ⟨_, h.symm⟩⟩]
  interval_cases n <;> decide +kernel
