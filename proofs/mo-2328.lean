import OMAStatements.S_mo_2328


theorem OMA.solution : type_of% @OMA.S_mo_2328.main :=
  ⟨fun f => ⟨f 1, fun x => by simpa [mul_comm] using map_rat_smul f x 1, fun q h => by simpa using (h 1).symm⟩,
    ⟨(Algebra.linearMap ℤ ℚ).range, fun h => by simpa using LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) 1, fun h => by
      obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 h (1 / 2)
      simpa [one_div, Rat.den_inv] using congrArg Rat.den (show (z : ℚ) = 1 / 2 from hz)⟩⟩
