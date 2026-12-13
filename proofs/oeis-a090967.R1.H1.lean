import OMAReductions.R_oeis_a090967_R1

-- P is a sound primality test (Ps): below 142 ^ 2, x > 1 is prime iff gcd(x, m!) = 1 for m = min(x - 1, 141).
-- The kernel runs the Goldbach search ok over the whole range in chunks (decide +kernel), and the found
-- witnesses give the statement.
namespace OMA.KS

def fct : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m + 1, q, h0, h => by
    rcases Nat.lt_or_ge q (m + 1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m + 1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem prime_of_gcd (p m : ℕ) (h1 : 1 < p) (h2 : p < (m + 1) * (m + 1)) (h3 : Nat.gcd p (fct m) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac ≤ m := by
    by_contra hge
    have : (m + 1) * (m + 1) ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct m) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos hlt)
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

def P (x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x 20164 &&
  (Nat.beq (Nat.gcd x (fct 141)) 1 || Nat.blt x 142 && Nat.beq (Nat.gcd x (fct (x - 1))) 1)

theorem Ps (x : ℕ) (h : P x = true) : x.Prime := by
  simp only [P, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3 | ⟨-, h3⟩⟩ := h
  · exact prime_of_gcd x 141 h1 (by omega) h3
  · exact prime_of_gcd x (x - 1) h1 (by rw [Nat.sub_add_cancel h1.le]; nlinarith) h3

def ok (n : ℕ) : Bool :=
  [3, 19, 281, 7, 1049, 5, 1621, 1787, 43, 457, 389, 101, 811, 197, 757, 1013, 1039, 23, 823, 1187, 1021, 1223, 79, 109, 2, 17].any fun c => P c && P (2 * n - c)

set_option maxHeartbeats 0 in
theorem c : ∀ i < 20, (List.range' (2 + 500 * i) 500).all ok = true := by
  intro i h; interval_cases i <;> decide +kernel

end OMA.KS

open OMA.KS in
theorem OMA.solution : OMA.R_oeis_a090967_R1.H1 := by
  intro n h1 h2
  have := List.all_eq_true.1 (c ((n - 2) / 500) (by omega)) n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [ok, List.any_eq_true, Bool.and_eq_true] at this
  obtain ⟨c, -, h3, h4⟩ := this
  have h5 := Ps _ h4
  exact ⟨c, 2 * n - c, Ps _ h3, h5, by have := h5.two_le; omega⟩
