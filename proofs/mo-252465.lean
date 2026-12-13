import OMAStatements.S_mo_252465


theorem OMA.solution : type_of% @OMA.S_mo_252465.main := fun n hn => ⟨fun d a b hab h => by
    have : NeZero n := ⟨by omega⟩
    rw [← zpow_mul, show a * d = 1 + n.totient * -b by linarith, zpow_add, zpow_one, zpow_mul, zpow_natCast, ZMod.pow_totient, one_zpow, mul_one],
  fun d => Int.isCoprime_iff_gcd_eq_one⟩
