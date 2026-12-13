import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1
import Mathlib

-- P is a sound trial-division primality test (Ps). The kernel runs the search ok over the whole range in
-- chunks (decide +kernel), and the found witnesses give the statement.
namespace OMA.KS

def pl : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro x d h; simp [pl] at h
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

def P (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem Ps (x : ℕ) (h : P x = true) : x.Prime := by
  simp only [P, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with rfl | ⟨⟨h1, h2⟩, h3⟩
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hd := Nat.minFac_dvd x
    have h5 : x.minFac % 2 = 1 := h4.eq_two_or_odd.resolve_left fun e => by rw [e] at hd; omega
    exact pl_sound _ _ _ h3 _ (by have := h4.two_le; omega) (by nlinarith [Nat.minFac_sq_le_self (show 0 < x by omega) hp]) (by omega) (Nat.mod_eq_zero_of_dvd hd)

def tw (p : ℕ) : Bool := P p && (P (p - 2) || P (p + 2))

theorem tws (p : ℕ) (h : tw p = true) : DubnerConjecture.IsTwinPrime p := by
  simp only [tw, Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨Ps _ h.1, h.2.imp (Ps _) (Ps _)⟩

def ok (n : ℕ) : Bool := n % 2 == 1 ||
  [4217, 4243, 4339, 4721, 4157, 4093, 4421, 4519, 5659, 4271, 4637, 5443, 4967, 4933, 5651, 3469, 7, 3, 3821, 3257, 5881,
    3169, 3671, 643, 4127, 1621, 4969, 4229, 5743, 2027, 6131, 191, 859, 1277, 107, 193, 4639, 641, 2713, 3559, 3583, 4091,
    3917, 523, 109, 3767, 71, 1451, 2143, 2269, 313, 1619, 1667, 7759, 349, 1607, 2029, 3461, 17, 103, 1697, 2087].any
    fun p => p < n && tw p && tw (n - p)

set_option maxHeartbeats 0 in
theorem c : ∀ i < 8, (List.range' (4209 + 724 * i) 724).all ok = true := by
  intro i h; interval_cases i <;> decide +kernel

end OMA.KS

open OMA.KS in
theorem OMA.solution : OMA.R_DubnerConjecture_dubner_conjecture_R1.H1 := by
  intro n h1 h2 he
  have := List.all_eq_true.1 (c ((n - 4209) / 724) (by omega)) n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [ok, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with h3 | ⟨p, -, ⟨h3, h4⟩, h5⟩
  · exact absurd (Nat.even_iff.1 he) (by omega)
  · exact ⟨p, n - p, tws _ h4, tws _ h5, by omega⟩
