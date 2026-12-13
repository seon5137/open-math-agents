import OMAStatements.S_mo_364992


theorem OMA.solution : type_of% @OMA.S_mo_364992.main := fun d x y hd hd' => by
  have hs := Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ 1 - d ^ 2 / 4)
  refine ⟨Real.sqrt_pos.2 (by nlinarith), fun ⟨h1, h2⟩ => ?_, fun ⟨hx, hy⟩ => ?_⟩
  · obtain rfl : x = d / 2 := by nlinarith
    exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination h1 - hs)⟩
  · subst hx
    rcases hy with rfl | rfl <;> constructor <;> linear_combination hs
