import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Every x in [1000000, 3400000] lies at most 490 above a prime: the kernel finds a prime in each block
-- of 245 consecutive numbers from 999510 on. Primes are certified by an exact test: for
-- 1845 <= k < 1845 * 1845, k is prime iff gcd(k, 1844!) = 1. The gcd-against-a-factorial idea follows
-- the merged proof of the sibling step Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.

namespace OMA.PG402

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

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B * B) (h3 : Nat.gcd p (fct (B - 1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B - 1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

/-- A sufficient primality test, sound below `1845 * 1845`. -/
def isP (k : ℕ) : Bool :=
  Nat.blt 1 k && Nat.blt k 3404025 && Nat.beq (Nat.gcd k (fct 1844)) 1

theorem isP_sound (k : ℕ) (h : isP k = true) : k.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  exact prime_of_gcd k 1845 h.1.1 (by omega) h.2

def ok (i : ℕ) : Bool := (List.range 245).any fun j => isP (999510 + 245 * i + j)

set_option maxHeartbeats 0 in
theorem c : (List.range 9797).all ok = true := by decide +kernel

end OMA.PG402

open OMA.PG402 in
theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro x h0 h1
  obtain ⟨j, hj, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 c ((x - 999755) / 245) (List.mem_range.2 (by omega)))
  simp only [List.mem_range] at hj
  exact ⟨_, isP_sound _ h, by omega, by omega⟩
