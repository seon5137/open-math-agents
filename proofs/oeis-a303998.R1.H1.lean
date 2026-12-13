import OMAReductions.R_oeis_a303998_R1

/-! Finite range of the A303998 conjecture: for every n from 3 to 10000, a kernel search over
k ≤ 14 and m ≤ 8 finds a prime p = 2n+1 - 2^k - binomial(2m, m), checked by trial division. -/

namespace OMA.A303998H1

open OMA.S_oeis_a303998

/-- The primes below 142. -/
def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

theorem ps_complete : ∀ q, q < 142 → q.Prime → q ∈ ps := by
  intro q hq hp
  interval_cases q <;> first | (simp [ps]; done) | (norm_num at hp)

/-- Trial division by the primes below 142. -/
def pt (p : ℕ) : Bool := ps.all fun q => decide (p < q * q) || (p % q != 0)

theorem prime_of_pt {p : ℕ} (h2 : 2 ≤ p) (hlt : p < 142 * 142) (h : pt p = true) : p.Prime := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hq := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hdv := Nat.minFac_dvd p
  have hq142 : p.minFac < 142 := by
    by_contra hge
    rw [not_lt] at hge
    have := Nat.mul_le_mul hge hge
    rw [sq] at hsq
    omega
  have hmem := ps_complete _ hq142 hq
  simp only [pt, List.all_eq_true] at h
  have hh := h _ hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hh
  rw [sq] at hsq
  rcases hh with hh | hh
  · omega
  · exact hh (Nat.mod_eq_zero_of_dvd hdv)

/-- Central binomial coefficients binomial(2m, m) for m = 1..8. -/
def cb (m : ℕ) : ℕ := [2, 6, 20, 70, 252, 924, 3432, 12870].getD (m - 1) 0

theorem cb_ok (m : ℕ) (h1 : 1 ≤ m) (h8 : m ≤ 8) : (2 * m).choose m = cb m := by
  interval_cases m <;> rfl

def good (n m k : ℕ) : Bool :=
  decide (2 ^ k + cb m + 2 ≤ 2 * n + 1) && decide (1 ≤ k) && decide (k ≤ n) &&
    decide (1 ≤ m) && decide (m ≤ 8) && decide (m ≤ n) &&
    decide (2 * n + 1 - 2 ^ k - cb m < 142 * 142) && pt (2 * n + 1 - 2 ^ k - cb m)

theorem good_sound (n m k : ℕ) (hg : good n m k = true) : 0 < a n := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hk1⟩, hkn⟩, hm1⟩, hm8⟩, hmn⟩, hlt⟩, hp⟩ := hg
  have hc := cb_ok m hm1 hm8
  have hpr : (2 * n + 1 - 2 ^ k - cb m).Prime :=
    prime_of_pt (by generalize 2 ^ k = P at *; omega) hlt hp
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(2 * n + 1 - 2 ^ k - cb m, k, m), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  refine ⟨⟨by generalize 2 ^ k = P at *; omega, ⟨hk1, hkn⟩, ⟨hm1, hmn⟩⟩, hpr, ?_⟩
  rw [hc]
  generalize 2 ^ k = P at *
  omega

def ok (n : ℕ) : Bool := (List.range 14).any fun k => (List.range 8).any fun m => good n (m + 1) (k + 1)

set_option maxHeartbeats 0 in
theorem c : (List.range 9998).all (fun i => ok (i + 3)) = true := by decide +kernel

end OMA.A303998H1

theorem OMA.solution : OMA.R_oeis_a303998_R1.H1 := by
  intro n h2 h10
  obtain ⟨k, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 OMA.A303998H1.c (n - 3) (List.mem_range.2 (by omega)))
  obtain ⟨m, -, h⟩ := List.any_eq_true.1 h
  rw [show n - 3 + 3 = n by omega] at h
  exact OMA.A303998H1.good_sound _ _ _ h
