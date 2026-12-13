import OMAStatements.S_mo_62
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_62.main := fun G _ _ _ H ⟨U, Z, hU, hZ, hs⟩ => closure_subset_iff_isClosed.1 fun g hg => by
  obtain ⟨h, hh, hH⟩ := mem_closure_iff.1 hg _ (hU.preimage (continuous_inv.mul continuous_const : Continuous fun x : G => x⁻¹ * g))
    (by simpa using (hs.le H.one_mem).1)
  have : h⁻¹ * g ∈ U ∩ Z := ⟨hh, closure_minimal (hs ▸ Set.inter_subset_right) hZ (by
    rw [← H.topologicalClosure_coe] at hg ⊢; exact H.topologicalClosure.mul_mem (H.topologicalClosure.inv_mem (H.le_topologicalClosure hH)) hg)⟩
  simpa using H.mul_mem hH (hs.ge this)
