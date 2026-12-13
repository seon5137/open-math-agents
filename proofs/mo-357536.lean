import OMAStatements.S_mo_357536


theorem OMA.solution : type_of% @OMA.S_mo_357536.main := fun n v w => by
  apply le_antisymm <;> simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨⟨1, -1, by module⟩, 0, 1, by module⟩, ⟨⟨1, 1, by module⟩, 0, 1, by module⟩]
