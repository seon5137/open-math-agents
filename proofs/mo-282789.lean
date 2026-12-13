import OMAStatements.S_mo_282789


theorem OMA.solution : type_of% @OMA.S_mo_282789.main := fun n k r E hk hr => by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := .univ) (t := E) (r := (· ∈ ·))
  simp [Finset.bipartiteAbove, Finset.bipartiteBelow, hr, Finset.sum_const_nat hk] at this
  exact ⟨this, this ▸ dvd_mul_left k _⟩
