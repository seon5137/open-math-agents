import OMAStatements.S_mo_504769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := fun G _ A B => ⟨fun hi => disjoint_iff.1 (Subgroup.disjoint_def.2 fun {x} hx hx' => by
    simpa using congr_arg (fun p => (p.1 : G)) (@hi (⟨x, hx⟩, ⟨x⁻¹, B.inv_mem hx'⟩) (1, 1) (by simp))),
  fun h => Subgroup.mul_injective_of_disjoint (disjoint_iff.2 h)⟩
