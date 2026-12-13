import OMAStatements.S_mo_464424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_464424.main := fun {A} f hf hns => by
  have : Infinite A := not_finite_iff_infinite.1 fun _ => hns (Finite.injective_iff_surjective.1 hf)
  let e := Infinite.natEmbedding A
  exact ⟨Set.range (e ∘ (2 * ·)), Set.infinite_range_of_injective (e.injective.comp fun _ _ h => by simpa using h),
    (Set.infinite_range_of_injective (e.injective.comp fun _ _ h => by simpa using h : Function.Injective (e ∘ (2 * · + 1)))).mono
      (by rintro _ ⟨n, rfl⟩ ⟨m, h⟩; have := e.injective h; simp at this <;> omega)⟩
