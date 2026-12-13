import OMAStatements.S_mo_286594
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_286594.main := fun n s hs => by
  obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card s.subset_univ (s.image compl).subset_univ
    (by simp [Finset.card_image_of_injective _ compl_injective]; omega)
  simp only [Finset.mem_inter, Finset.mem_image] at ha
  obtain ⟨has, b, hb, rfl⟩ := ha
  exact ⟨bᶜ, has, b, hb, fun _ => Finset.mem_compl⟩
