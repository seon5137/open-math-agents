import OMAReductions.R_oeis_a292581_R1

namespace OMA.Sol_oeis_a292581_R1_H1

def ok (n : ℕ) : Bool := (List.range 105).any fun x => Nat.blt n (4 * x) &&
  (List.range 300).any fun y => Nat.blt (n * (x + y)) (4 * x * y) && Nat.beq (n * x * y % (4 * x * y - n * (x + y))) 0

set_option maxHeartbeats 0 in
theorem c (t : ℕ) (ht : t < 13) : (List.range 23).all (fun i => ok (23 * t + i + 2)) = true := by
  interval_cases t <;> decide +kernel

end OMA.Sol_oeis_a292581_R1_H1

theorem OMA.solution : OMA.R_oeis_a292581_R1.H1 := by
  intro n hn h1
  obtain ⟨x, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (OMA.Sol_oeis_a292581_R1_H1.c ((n - 2) / 23) (by omega))
    ((n - 2) % 23) (List.mem_range.2 (by omega)))
  simp only [Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, Nat.beq_eq,
    show 23 * ((n - 2) / 23) + (n - 2) % 23 + 2 = n by omega] at h
  obtain ⟨hx, y, -, hd, hm⟩ := h
  obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero hm
  have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; simp at hz; omega)
  have e : n * x * y + n * (x + y) * z = 4 * x * y * z := by
    rw [hz, ← Nat.add_mul, Nat.sub_add_cancel hd.le]
  refine ⟨x, y, z, by omega, hy, hz0, ?_⟩
  have e' : (n : ℚ) * x * y + n * (x + y) * z = 4 * x * y * z := by exact_mod_cast e
  have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [div_add_div _ _ hx' hy', div_add_div _ _ (mul_ne_zero hx' hy') (Nat.cast_ne_zero.2 (by omega)),
    div_eq_div_iff (Nat.cast_ne_zero.2 (by omega)) (mul_ne_zero (mul_ne_zero hx' hy') (Nat.cast_ne_zero.2 (by omega)))]
  linear_combination (-1 : ℚ) * e'
