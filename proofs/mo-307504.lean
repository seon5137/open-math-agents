import OMAStatements.S_mo_307504

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307504.main) := fun h => by
  have i : ∀ a b : Fin 1 → ℝ, a ≠ b → Function.Injective ![a, b] := fun a b h i j => by
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  have := h 2 1 le_rfl le_rfl (i 0 1 (by simp)) (i 1 0 (by simp))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact absurd (@this 0 1 (funext fun _ => by simp)) (by decide)
