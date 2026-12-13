import OMAStatements.S_mo_405424

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405424.main) := fun h => by
  obtain ⟨y, -, u⟩ := (Nat.card_eq_two_iff' 0).1 h
  have := (u (AddEquiv.neg _) fun e => by simpa using DFunLike.congr_fun e (1, 0)).trans
    (u ⟨⟨fun p => (p.1, p.2 + p.1), fun p => (p.1, p.2 + p.1), fun p => by simp [add_assoc, CharTwo.add_self_eq_zero],
      fun p => by simp [add_assoc, CharTwo.add_self_eq_zero]⟩, fun p q => Prod.ext rfl (by simp; ring)⟩
      fun e => by simpa using DFunLike.congr_fun e (1, 0)).symm
  simpa using DFunLike.congr_fun this (1, 0)
