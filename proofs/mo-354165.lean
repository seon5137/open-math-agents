import OMAStatements.S_mo_354165


theorem OMA.solution : type_of% @OMA.S_mo_354165.main := fun G h => SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom (F := ⊤) fun G' hfin => by
  have C := (h (hfin.bddAbove.choose + 1)).some
  exact ⟨fun v => C ⟨v.1, Nat.lt_succ_of_le (hfin.bddAbove.choose_spec v.2)⟩, fun hab => C.valid (by simpa using G'.adj_sub hab)⟩
