import OMAReductions.R_oeis_a346275_R1

namespace OMA.Sol_oeis_a346275_R1_H1

theorem wit (x p : ℕ) (hp : 2 ≤ p) (h : x % p = 0) (hlt : p < x) : ¬ x.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) hp hlt

def ok (n : ℕ) : Bool := (List.range 12).any fun i => (List.range 50).any fun p => Nat.blt i n &&
  Nat.blt 1 p && Nat.beq (((10 ^ n - 1) / 9 + 2 * 10 ^ i) % p) 0 && Nat.blt p ((10 ^ n - 1) / 9 + 2 * 10 ^ i)

set_option maxHeartbeats 0 in
theorem c : (List.range 997).all (fun j => ok (j + 4)) = true := by decide +kernel

end OMA.Sol_oeis_a346275_R1_H1

theorem OMA.solution : OMA.R_oeis_a346275_R1.H1 := by
  intro n h4 h1000
  obtain ⟨i, -, h⟩ := List.any_eq_true.1
    (List.all_eq_true.1 OMA.Sol_oeis_a346275_R1_H1.c (n - 4) (List.mem_range.2 (by omega)))
  obtain ⟨p, -, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, show n - 4 + 4 = n by omega] at h
  exact ⟨i, h.1.1.1, OMA.Sol_oeis_a346275_R1_H1.wit _ p h.1.1.2 h.1.2 h.2⟩
