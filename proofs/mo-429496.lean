import OMAStatements.S_mo_429496

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := fun x =>
  ⟨fun h => by
    have := h 0
    norm_num at this
    constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le (x - 1), le_abs_self (x - 1)],
   fun ⟨a, b⟩ z => by
    rw [abs_of_nonneg a, abs_of_nonpos (by linarith)]
    linarith [le_abs_self z, neg_abs_le (z - 1)]⟩
