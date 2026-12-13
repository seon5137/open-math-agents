import OMAReductions.R_oeis_a237253_R1
import Mathlib

/-! The kernel walks `j = 0, 1, 2, ...`, certifying each `j` prime (trial division) or composite
(a divisor), and matches the primes against a list `PL` of the first 2749 primes, so that
`Nat.nth Nat.Prime i = PL[i]`. For each `7 < n ≤ 80` a witness `k` is checked: `φ(k) ± 1` and
`prime(prime(prime(n - k))) - 2` are prime. -/

namespace OMA.Helpers.A237253H1

/-- Trial division by `d, d + 2, d + 4, ...` with fuel `f`; `true` means no divisor was found
below the square root. -/
def td (n f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (ih (d + 2)))) f

/-- A kernel-friendly primality test. -/
def isP (n : ℕ) : Bool := Nat.beq n 2 || (Nat.ble 2 n && !Nat.beq (n % 2) 0 && td n n 3)

theorem td_zero (n d : ℕ) : td n 0 d = false := rfl

theorem td_succ (n f d : ℕ) : td n (f + 1) d =
    cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (td n f (d + 2))) := rfl

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro e
  rw [e, Nat.beq_refl] at h
  exact Bool.noConfusion h

theorem blt_false_of_not {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hc) h

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m * m ≤ n → m % 2 = d % 2 → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [td_zero] at h
  | succ f ih =>
    intro d h m hdm hmm hpar hdvd
    rw [td_succ] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [blt_false_of_not h1] at h
      by_cases h2 : n % d = 0
      · have hb2 : Nat.beq (n % d) 0 = true := by rw [h2]; rfl
        rw [hb2] at h
        exact Bool.noConfusion h
      · rw [beq_false_of_ne h2] at h
        simp only [cond_false] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 2) h m (by omega) hmm (by omega) hdvd

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨h2, hodd⟩, htd⟩
  · have : n = 2 := Nat.eq_of_beq_eq_true h
    subst this
    exact Nat.prime_two
  · have h2' : 2 ≤ n := Nat.le_of_ble_eq_true h2
    have hodd' : n % 2 ≠ 0 := ne_of_beq_false hodd
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2', fun m hm hms hdvd => ?_⟩
    rw [Nat.le_sqrt] at hms
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact hodd' (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero he).trans hdvd))
    · have hm3 : 3 ≤ m := by omega
      exact td_sound n n 3 htd m hm3 hms (by omega) hdvd


/-- Some `d' ≥ d` with `d' * d' ≤ n` divides `n` (fuel `f`). -/
def hasDiv (n : ℕ) (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt n (d * d)) false (cond (Nat.beq (n % d) 0) true (ih (d + 1)))) f

theorem hasDiv_sound (n : ℕ) : ∀ f d, 2 ≤ d → hasDiv n f d = true → ¬ n.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; exact absurd h (by simp [hasDiv])
  | succ f ih =>
    intro d hd h
    have h' : cond (Nat.blt n (d * d)) false (cond (Nat.beq (n % d) 0) true (hasDiv n f (d + 1)))
      = true := h
    cases hb : Nat.blt n (d * d)
    · rw [hb, cond_false] at h'
      cases hm : Nat.beq (n % d) 0
      · rw [hm, cond_false] at h'
        exact ih (d + 1) (by omega) h'
      · simp only [Nat.beq_eq] at hm
        have hb' : ¬ n < d * d := fun hc => by
          rw [show Nat.blt n (d * d) = true from Nat.blt_eq.mpr hc] at hb
          cases hb
        intro hp
        have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero hm
        rcases (Nat.dvd_prime hp).mp hdv with e | e
        · omega
        · subst e
          have := hp.two_le
          nlinarith
    · rw [hb] at h'
      simp at h'

/-- The first primes. -/
def PL : List ℕ := (List.range 24860).filter fun x =>
  if x < 158 then isP x else Nat.beq (Nat.gcd x (Nat.factorial 157)) 1

/-- Walk `j, j + 1, ...` (fuel `f`), matching the primes in order against `L`. -/
def walk (f : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ L => L.isEmpty)
    (fun _ ih j L => match L with
      | [] => true
      | x :: L' => cond (isP j) (Nat.beq x j && ih (j + 1) L')
          ((Nat.blt j 2 || hasDiv j j 2) && ih (j + 1) (x :: L'))) f

theorem walk_sound : ∀ f j L c, walk f j L = true → Nat.count Nat.Prime j = c →
    ∀ i, (hi : i < L.length) → Nat.nth Nat.Prime (c + i) = L[i] := by
  intro f
  induction f with
  | zero =>
    intro j L c h _ i hi
    have : L = [] := by simpa [walk] using h
    subst this; simp at hi
  | succ f ih =>
    intro j L c h hc i hi
    rcases L with _ | ⟨x, L'⟩
    · simp at hi
    have h' : cond (isP j) (Nat.beq x j && walk f (j + 1) L')
        ((Nat.blt j 2 || hasDiv j j 2) && walk f (j + 1) (x :: L')) = true := h
    cases hp : isP j
    · rw [hp, cond_false, Bool.and_eq_true, Bool.or_eq_true] at h'
      have hnp : ¬ j.Prime := by
        rcases h'.1 with h1 | h1
        · simp only [Nat.blt_eq] at h1
          intro hj; have := hj.two_le; omega
        · exact hasDiv_sound j j 2 le_rfl h1
      have hc' : Nat.count Nat.Prime (j + 1) = c := by
        rw [Nat.count_succ, if_neg hnp, hc, add_zero]
      exact ih (j + 1) (x :: L') c h'.2 hc' i hi
    · rw [hp, cond_true, Bool.and_eq_true] at h'
      have hxj : x = j := by simpa using h'.1
      have hjp : j.Prime := isP_sound j hp
      rcases i with _ | i
      · simp only [List.getElem_cons_zero, add_zero]
        rw [hxj, ← hc]
        exact Nat.nth_count hjp
      · have hc' : Nat.count Nat.Prime (j + 1) = c + 1 := by
          rw [Nat.count_succ, if_pos hjp, hc]
        have := ih (j + 1) L' (c + 1) h'.2 hc' i (by simp at hi; omega)
        simp only [List.getElem_cons_succ]
        rw [← this]
        congr 1
        omega

theorem walk_PL : walk 24861 0 PL = true := by decide +kernel

theorem nth_PL (i : ℕ) (hi : i < PL.length) : Nat.nth Nat.Prime i = PL.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi]
  have := walk_sound _ 0 PL 0 walk_PL (by simp) i hi
  simpa using this

/-- `prime (prime (prime i))` read from `PL`, with `pr j = PL[j - 1]`. -/
def ppp (i : ℕ) : ℕ := PL.getD (PL.getD (PL.getD (i - 1) 0 - 1) 0 - 1) 0

/-- The check of a witness `k` for `n`. -/
def good (n k : ℕ) : Bool :=
  Nat.blt 0 k && Nat.blt k n && isP (Nat.totient k - 1) && isP (Nat.totient k + 1) &&
    Nat.blt (n - k - 1) 2749 && Nat.blt (PL.getD (n - k - 1) 0 - 1) 2749 &&
    Nat.blt (PL.getD (PL.getD (n - k - 1) 0 - 1) 0 - 1) 2749 &&
    Nat.ble 1 (n - k) && Nat.ble 1 (PL.getD (n - k - 1) 0) &&
    Nat.ble 1 (PL.getD (PL.getD (n - k - 1) 0 - 1) 0) && isP (ppp (n - k) - 2)

/-- Witnesses for `n = 8, ..., 80`. -/
def W : List ℕ := [5, 8, 7, 8, 9, 10, 13, 12, 13, 14, 5, 5, 7, 7, 8, 9, 10, 12, 12, 13, 5, 5, 7, 7, 8, 5, 10, 5, 8, 7, 5, 9, 5, 8, 7, 8, 9, 5, 13, 7, 8, 9, 10, 5, 12, 7, 8, 9, 10, 27, 12, 13, 14, 21, 27, 28, 18, 19, 26, 21, 28, 36, 42, 31, 26, 27, 5, 5, 7, 7, 5, 9, 7]

/-- `okW L s` checks `n = s + 1, s + 2, ...` against the witnesses in `L`. -/
def okW (L : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih s => good (s + 1) w && ih (s + 1)) L

theorem okW_sound : ∀ L s, okW L s = true → ∀ n, s < n → n ≤ s + L.length →
    ∃ w, good n w = true := by
  intro L
  induction L with
  | nil => intro s _ n h1 h2; simp at h2; omega
  | cons w L ih =>
    intro s hw n h1 h2
    have hw' : (good (s + 1) w && okW L (s + 1)) = true := hw
    rw [Bool.and_eq_true] at hw'
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h | hlt
    · subst h; exact ⟨w, hw'.1⟩
    · exact ih (s + 1) hw'.2 n (by omega) (by simp at h2; omega)

theorem okW_true : okW W 7 = true := by decide +kernel

theorem W_length : W.length = 73 := by decide +kernel

theorem PL_length : PL.length = 2749 := by decide +kernel

theorem pr_eq (j : ℕ) (h1 : 1 ≤ j) (h2 : j - 1 < 2749) :
    OMA.S_oeis_a237253.pr j = PL.getD (j - 1) 0 := by
  unfold OMA.S_oeis_a237253.pr
  exact nth_PL _ (by rw [PL_length]; omega)

end OMA.Helpers.A237253H1

open OMA.Helpers.A237253H1 in
theorem OMA.solution : OMA.R_oeis_a237253_R1.H1 := by
  intro n h7 h80
  obtain ⟨k, hk⟩ := okW_sound W 7 okW_true n h7 (by rw [W_length]; omega)
  unfold good at hk
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hp1⟩, hp2⟩, hb1⟩, hb2⟩, hb3⟩, hc1⟩, hc2⟩, hc3⟩, hp3⟩ := hk
  have e : OMA.S_oeis_a237253.pr (OMA.S_oeis_a237253.pr (OMA.S_oeis_a237253.pr (n - k))) =
      ppp (n - k) := by
    unfold ppp
    rw [pr_eq (n - k) hc1 hb1, pr_eq _ hc2 hb2, pr_eq _ hc3 hb3]
  unfold OMA.S_oeis_a237253.a
  have hfin : {j : ℕ | 0 < j ∧ j < n ∧ (Nat.totient j - 1).Prime ∧ (Nat.totient j + 1).Prime ∧
      (OMA.S_oeis_a237253.pr (OMA.S_oeis_a237253.pr (OMA.S_oeis_a237253.pr (n - j))) - 2).Prime}.Finite :=
    (Set.finite_Iio n).subset (fun j hj => hj.2.1)
  rw [Set.ncard_pos hfin]
  exact ⟨k, hk0, hkn, isP_sound _ hp1, isP_sound _ hp2, by rw [e]; exact isP_sound _ hp3⟩
