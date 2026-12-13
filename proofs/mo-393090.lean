import OMAStatements.S_mo_393090


theorem OMA.solution : type_of% @OMA.S_mo_393090.main := fun f a b x hf hf0 hax hxb h => by
  rcases h with h | h
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one (continuousOn_const.add hf)
      (show x ∈ Set.Icc (a + f 0) (a + f 1) by rw [hf0, add_zero]; exact ⟨hax, h.le⟩)
    exact ⟨t, ht, .inl e.symm⟩
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one (continuousOn_const.add hf)
      (show x ∈ Set.Icc (b + f 1) (b + f 0) by rw [hf0, add_zero]; exact ⟨h.le, hxb⟩)
    exact ⟨t, ht, .inr e.symm⟩
