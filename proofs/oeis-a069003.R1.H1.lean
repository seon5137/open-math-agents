import OMAReductions.R_oeis_a069003_R1
import Mathlib

namespace PtestCore

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

end PtestCore


namespace PListCore

open PtestCore

def L : List ℕ := (List.range 3001).filter ptest

/-- Primality test for `x < 3001 ^ 2` by trial division with the primes below 3001. -/
def pB (x : ℕ) : Bool := decide (2 ≤ x) && decide (x < 3001 * 3001) && L.all (fun p => decide (x < p * p) || x % p != 0)

theorem pB_sound (x : ℕ) (h : pB x = true) : x.Prime := by
  simp only [pB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hp
  have hx1 : x ≠ 1 := by omega
  have hm := Nat.minFac_prime hx1
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
  have hsq' : x.minFac * x.minFac ≤ x := by rw [← pow_two]; exact hsq
  have hm3 : x.minFac < 3001 := by
    by_contra hc
    have : 3001 * 3001 ≤ x.minFac * x.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmem : x.minFac ∈ L := List.mem_filter.2 ⟨List.mem_range.2 hm3, (ptest_iff _).2 hm⟩
  rcases hall _ hmem with h | h
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

end PListCore



namespace OMAFaddatA069003

open PtestCore PListCore

def good (n d : ℕ) : Bool := pB (n ^ 2 + d ^ 2) && decide (d * d ≤ 16 * (n + 1))

def ok (n : ℕ) : Bool := (List.range 119).any (good n)

set_option maxHeartbeats 0 in
theorem c (t : ℕ) (ht : t < 3) : (List.range 1000).all (fun i => ok (1000 * t + 1 + i)) = true := by
  interval_cases t <;> decide +kernel

end OMAFaddatA069003

open OMAFaddatA069003 PListCore in
theorem OMA.solution : OMA.R_oeis_a069003_R1.H1 := by
  intro n h1 hn
  have h := List.all_eq_true.1 (c ((n - 1) / 1000) (by omega)) ((n - 1) % 1000)
    (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [show 1000 * ((n - 1) / 1000) + 1 + (n - 1) % 1000 = n by omega] at h
  obtain ⟨d, -, hd⟩ := List.any_eq_true.1 h
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨hp, hdd⟩ := hd
  have hpr := pB_sound _ hp
  refine ⟨⟨d, hpr⟩, ?_⟩
  have hle : OMA.S_oeis_a069003.a n ≤ d := Nat.sInf_le hpr
  have hle' : (OMA.S_oeis_a069003.a n : ℝ) ≤ d := by exact_mod_cast hle
  have hdd' : (d : ℝ) * d ≤ 16 * ((n : ℝ) + 1) := by exact_mod_cast hdd
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
  have hs0 := Real.sqrt_nonneg ((n : ℝ) + 1)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : (d : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) + 1) := by nlinarith
  linarith
