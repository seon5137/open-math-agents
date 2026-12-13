import OMAReductions.R_OeisA34693_exists_k_stronger_R1
import Mathlib

/-! For each n ≤ 200000 a kernel search finds the least k ≤ 144 with (k-1)^4 < n^3 and nk+1 prime.
Primes up to 5400 are tested by trial division, larger ones by a gcd against 5400!. -/

namespace OMA.PrimeRange34693

private theorem real_bound {n k : ℕ} (hk : 0 < k) (h : (k-1)^4 < n^3) :
    (k : ℝ) < 1 + (Real.nthRoot 4 n)^3 := by
  have h0 : 0 ≤ (n : ℝ) := by positivity
  have h4 : (Real.nthRoot 4 (n : ℝ)) ^ (4 : ℕ) = n := Real.pow_nthRoot _ (.inl ⟨by decide, h0⟩)
  have he : ((Real.nthRoot 4 (n : ℝ)) ^ (3 : ℕ)) ^ (4 : ℕ) = (n : ℝ)^3 := by
    rw [← pow_mul, Nat.mul_comm 3 4, pow_mul, h4]
  have hd : (((k-1 : ℕ) : ℝ))^4 < ((Real.nthRoot 4 (n : ℝ)) ^ (3 : ℕ))^4 := by
    rw [he]; exact_mod_cast h
  have hx : ((k-1 : ℕ) : ℝ) < (Real.nthRoot 4 (n : ℝ))^3 := by
    by_contra! hc
    have hy : 0 ≤ Real.nthRoot 4 (n : ℝ) := by
      rw [Real.nthRoot_of_nonneg h0]; positivity
    exact (not_le_of_gt hd) (pow_le_pow_left₀ (by positivity) hc 4)
  rw [Nat.cast_sub hk, Nat.cast_one] at hx
  linarith

private def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, d => if p < d*d then true else (p%d != 0) && trial p t (d+1)

private theorem trial_sound {p : ℕ} (t d q : ℕ) (h : trial p t d = true)
    (hd : d ≤ q) (hq : q*q ≤ p) : ¬q ∣ p := by
  induction t generalizing d with
  | zero => simp [trial] at h
  | succ t ih =>
    simp only [trial] at h
    split at h
    · have := Nat.mul_le_mul hd hd
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases eq_or_ne q d with rfl | hh
      · exact fun e => h.1 (Nat.mod_eq_zero_of_dvd e)
      · exact ih (d+1) h.2 (by omega)

theorem prime_of_gcd (p m : ℕ) (h1 : 1 < p) (h2 : p < (m + 1) * (m + 1)) (h3 : Nat.gcd p m.factorial = 1) : p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac ≤ m := by
    by_contra hge
    have : (m + 1) * (m + 1) ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p m.factorial := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hq.pos hlt)
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

def P (x : ℕ) : Bool := Nat.blt 1 x && (Nat.ble x 5400 && trial x 100 2 ||
  Nat.blt x 29170801 && Nat.beq (Nat.gcd x (Nat.factorial 5400)) 1)

theorem Ps (x : ℕ) (h : P x = true) : x.Prime := by
  simp only [P, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨h1, ⟨-, h2⟩ | ⟨h4, h3⟩⟩ := h
  · by_contra hn
    have hm := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    exact trial_sound _ _ _ h2 (Nat.minFac_prime (by omega : x ≠ 1)).two_le
      (by simpa [sq] using hm) (Nat.minFac_dvd x)
  · exact prime_of_gcd x 5400 h1 (by omega) h3

def ok (n : ℕ) : Bool := (List.range 144).any fun j => Nat.blt (j ^ 4) (n ^ 3) && P (n * (j + 1) + 1)

set_option maxHeartbeats 0 in
theorem c (t : ℕ) (ht : t < 8) : (List.range 25000).all (fun i => ok (25000 * t + 1 + i)) = true := by
  interval_cases t <;> decide +kernel

end OMA.PrimeRange34693

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R1.H1 := by
  intro n hn hmax
  have h := List.all_eq_true.1 (OMA.PrimeRange34693.c ((n - 1) / 25000) (by omega)) ((n - 1) % 25000)
    (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [show 25000 * ((n - 1) / 25000) + 1 + (n - 1) % 25000 = n by omega] at h
  obtain ⟨j, -, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨j + 1, OMA.PrimeRange34693.real_bound (by omega) (by simpa using h.1),
    OMA.PrimeRange34693.Ps _ h.2⟩
