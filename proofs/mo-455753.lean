import OMAStatements.S_mo_455753

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455753.main) := fun h => by
  have e : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := funext fun x => by simp
  obtain ⟨x, h1, h2⟩ := (((h (fun x => x ^ 3) (by fun_prop) (by simp) (by simp [e])).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
  simp at h1
  nlinarith [pow_pos (neg_pos.2 h2) 3]
