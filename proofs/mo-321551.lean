import OMAStatements.S_mo_321551


theorem OMA.solution : type_of% @OMA.S_mo_321551.main := fun L _ ρ hρ hmod x y z hxz =>
  (le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)).eq_of_not_lt fun h => by
    have := hρ h
    have := hmod x (y ⊓ z)
    have := hmod (x ⊔ y) z
    have := hmod x y
    have := hmod y z
    have := congrArg ρ (show x ⊓ (y ⊓ z) = x ⊓ y by rw [inf_left_comm, inf_eq_left.2 hxz, inf_comm])
    have := congrArg ρ (show x ⊔ y ⊔ z = y ⊔ z by rw [sup_comm x, sup_assoc, sup_eq_right.2 hxz])
    omega
