import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1
import Mathlib

/-!
# The finite prefix 7000 < n <= 6034457

The kernel builds the blocks itself: from a block start `a` take the largest primes
`q ≤ a` and `p ≤ min (2a-1) (q+a)`, and end the block at `(p+s)/2`, where `s` is the largest
number with `2(s+1)^2 > p+s` reached by stepping up from the previous block's `s`.
Primes are certified by `gcd x 3500! = 1`, exact for `3500 < x < 3501^2`.
-/

namespace PW

abbrev G (n : ℕ) : Prop := ∃ p q : ℕ,
  p.Prime ∧ q.Prime ∧ n < p ∧ p < 2*n ∧ (2*n-p)^2 ≤ n ∧ max (p-n) (n/2+1) ≤ q ∧ q ≤ n

theorem gf (x : ℕ) (h1 : 3500 < x) (h2 : x < 3501 * 3501) (h : Nat.gcd x (Nat.factorial 3500) = 1) :
    x.Prime := by
  by_contra hp
  have hq := Nat.minFac_prime (show x ≠ 1 by omega)
  have := Nat.minFac_sq_le_self (by omega) hp
  have hle : x.minFac ≤ 3500 := by nlinarith
  exact hq.ne_one (Nat.dvd_one.1 (h ▸ Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial hq.pos hle)))

def isP (k : ℕ) : Bool := Nat.gcd k (Nat.factorial 3500) == 1

def row (p q a m : ℕ) : Bool :=
  isP p && isP q && decide (3500 < q ∧ p < 3501 * 3501 ∧ m < p ∧ p < 2 * a ∧ (2 * m - p) ^ 2 ≤ m ∧
    p ≤ q + a ∧ m < 2 * q ∧ q ≤ a)

theorem row_sound {p q a m : ℕ} (h : row p q a m = true) (n : ℕ) (h0 : a ≤ n) (h1 : n ≤ m) : G n := by
  simp only [row, isP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hp, hq⟩, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨p, q, gf p (by omega) h4 hp, gf q h3 (by omega) hq, by omega, by omega, ?_,
    max_le (by omega) (by omega), by omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [show 2 * (n + d) - p = 2 * n - p + 2 * d by omega] at h7
  nlinarith [Nat.le_mul_self d, Nat.zero_le ((2 * n - p) * d)]

def prv : ℕ → ℕ → ℕ
  | 0, k => k
  | f+1, k => bif isP k then k else prv f (k - 1)

def adv : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => t
  | f+1, p, t => bif Nat.ble (2 * (t + 1) * (t + 1)) (p + t) then adv f p (t + 1) else t

def blk (a t : ℕ) : ℕ × ℕ × ℕ :=
  let q := prv 160 a
  let p := prv 160 (min (2 * a - 1) (q + a))
  (p, q, adv 3000 p t)

def go : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1, a, t, e => match blk a t with
    | (p, q, s) => row p q a ((p + s) / 2) && (Nat.blt e ((p + s) / 2 + 1) || go f ((p + s) / 2 + 1) s e)

theorem go_sound : ∀ f a t e, go f a t e = true → ∀ n, a ≤ n → n ≤ e → G n
  | 0, _, _, _, h, _, _, _ => by simp [go] at h
  | f+1, a, t, e, h, n, h0, h1 => by
    rw [go] at h
    generalize blk a t = b at h
    obtain ⟨p, q, s⟩ := b
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    obtain ⟨hr, h2 | h2⟩ := h
    · exact row_sound hr n h0 (by omega)
    · by_cases hn : n ≤ (p + s) / 2
      · exact row_sound hr n h0 hn
      · exact go_sound f _ s e h2 n (by omega) h1

theorem r0 : go 2000 7001 0 291429 = true := by decide +kernel
theorem r1 : go 2000 291430 0 1029248 = true := by decide +kernel
theorem r2 : go 2000 1029249 0 2231015 = true := by decide +kernel
theorem r3 : go 2000 2231016 0 3900363 = true := by decide +kernel
theorem r4 : go 2000 3900364 0 6034457 = true := by decide +kernel

end PW

theorem OMA.solution :
    OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1.H1 := by
  intro n h0 h1
  by_cases c0 : n ≤ 291429
  · exact PW.go_sound _ _ _ _ PW.r0 n (by omega) c0
  by_cases c1 : n ≤ 1029248
  · exact PW.go_sound _ _ _ _ PW.r1 n (by omega) c1
  by_cases c2 : n ≤ 2231015
  · exact PW.go_sound _ _ _ _ PW.r2 n (by omega) c2
  by_cases c3 : n ≤ 3900363
  · exact PW.go_sound _ _ _ _ PW.r3 n (by omega) c3
  exact PW.go_sound _ _ _ _ PW.r4 n (by omega) h1
