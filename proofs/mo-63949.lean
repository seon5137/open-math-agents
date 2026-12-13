import OMAStatements.S_mo_63949

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := fun p x h => by
  have e : ∀ y, p < y → deriv (fun z => |z - p|) y = 1 := fun y hy => by
    rw [Filter.EventuallyEq.deriv_eq (f := fun z => z - p) ((eventually_gt_nhds hy).mono fun z hz => abs_of_pos (sub_pos.2 hz))]; simp
  exact ⟨e x h, by rw [Filter.EventuallyEq.deriv_eq (f := fun _ => 1) ((eventually_gt_nhds h).mono e)]; simp⟩
