import OMAStatements.S_mo_380342

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := fun L r hr hL => by
  rw [show {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < r} = Set.Ioo 0 r ∪ Set.Ioo (L - r) L by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union, min_lt_iff, abs_lt]; grind,
    MeasureTheory.measure_union (Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add] <;> [ring_nf; linarith; linarith]
