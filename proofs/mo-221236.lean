import OMAStatements.S_mo_221236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := fun κ _ => not_le.1 fun h => by
  obtain ⟨s, hs, hc⟩ := Order.exists_cof_eq (κ → ℕ)
  obtain ⟨e⟩ : Cardinal.mk s ≤ Cardinal.mk κ := hc ▸ h
  obtain ⟨b, hb, hgb⟩ := hs (Function.extend e (fun x => x.1 (e x) + 1) 0)
  simpa [e.injective.extend_apply] using hgb (e ⟨b, hb⟩)
