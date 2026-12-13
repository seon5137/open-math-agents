import OMAReductions.R_oeis_a236472_R1

/-! oeis-a236472.R1.H1: the range `330 ≤ n ≤ 800`, one explicit `k` per `n`.
Primes below 61 certify (by trial division) primality below 3721 and generate the primes
below 160, which certify primality below 25600. Ten chained upward walks with a running prime
count identify the first 2789 primes as `Nat.nth Nat.Prime 0, ..., 2788` (via `Nat.nth_count`).
The 471 cases are then checked by kernel evaluation in chunks of 10. The kernel checks are
stated as `def`s so that they elaborate one after another, which bounds memory. -/

namespace OMA.P_oeis_a236472_R1_H1

/-- Trial division of `m` by the members of `S` up to `√m`. -/
def td (S : List ℕ) (m : ℕ) : Bool := 2 ≤ m && S.all (fun d => m < d * d || m % d != 0)

theorem td_prime (S : List ℕ) (B : ℕ) (hS : ∀ d, d < B → d.Prime → d ∈ S) (m : ℕ)
    (hm : m < B * B) (h : td S m = true) : m.Prime := by
  simp only [td, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hlt : m.minFac < B := by
    by_contra hc
    have : B * B ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases hall _ (hS _ hlt hp) with h | h
  · rw [sq] at hsq; omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

theorem prime_td (S : List ℕ) (hS : ∀ d ∈ S, d.Prime) (m : ℕ) (hm : m.Prime) : td S m = true := by
  simp only [td, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨hm.two_le, fun d hd => ?_⟩
  by_cases h : m < d * d
  · exact Or.inl h
  · right
    intro hmod
    have hd2 := (hS d hd).two_le
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · subst h1
      have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd2
      omega

/-- Walk upwards from `v`, keeping `c = count Prime v`; the targets `t :: ts` are to be the
primes with indices `j, j + 1, ...`. -/
def walk (S : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, _, _, [] => true
  | f + 1, v, c, j, t :: ts =>
    if v = t then (c == j && td S v && walk S f (v + 1) (c + 1) (j + 1) ts)
    else if v < t then walk S f (v + 1) (c + if td S v then 1 else 0) j (t :: ts)
    else false

theorem walk_ok (S : List ℕ) (V : ℕ) (hS : ∀ x, x < V → (td S x = true ↔ x.Prime)) :
    ∀ f v c j ts, walk S f v c j ts = true → c = Nat.count Nat.Prime v → (∀ t ∈ ts, t < V) →
      ∀ i (hi : i < ts.length), Nat.nth Nat.Prime (j + i) = ts[i] := by
  intro f
  induction f with
  | zero => intro v c j ts h; simp [walk] at h
  | succ f ih =>
    intro v c j ts h hc hV i hi
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      have htV : t < V := hV t (by simp)
      simp only [walk] at h
      by_cases h1 : v = t
      · rw [if_pos h1] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hcj, htd⟩, hw⟩ := h
        subst h1
        have hp : v.Prime := (hS v htV).mp htd
        cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [← hcj, hc, Nat.nth_count hp]
        | succ i =>
          have := ih (v + 1) (c + 1) (j + 1) ts hw (by rw [Nat.count_succ, if_pos hp, hc])
            (fun t ht => hV t (List.mem_cons_of_mem _ ht)) i (by simp at hi; omega)
          rw [List.getElem_cons_succ, ← this]
          congr 1
          omega
      · rw [if_neg h1] at h
        by_cases h2 : v < t
        · rw [if_pos h2] at h
          have hvV : v < V := lt_trans h2 htV
          apply ih (v + 1) _ j (t :: ts) h _ hV i hi
          rw [Nat.count_succ, hc]
          by_cases hp : v.Prime
          · rw [if_pos hp, if_pos ((hS v hvV).mpr hp)]
          · rw [if_neg hp, if_neg (fun h => hp ((hS v hvV).mp h))]
        · rw [if_neg h2] at h
          exact absurd h Bool.false_ne_true

def SP0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

theorem SP0_complete : ∀ d, d < 61 → d.Prime → d ∈ SP0 := by decide +kernel

theorem SP0_prime : ∀ d ∈ SP0, d.Prime := by decide +kernel

theorem td0 (x : ℕ) (hx : x < 3721) : td SP0 x = true ↔ x.Prime :=
  ⟨td_prime SP0 61 SP0_complete x (by omega), prime_td SP0 SP0_prime x⟩

/-- The primes below 160. -/
def SPm : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

theorem SPm_complete : ∀ d, d < 160 → d.Prime → d ∈ SPm := by decide +kernel

theorem SPm_prime : ∀ d ∈ SPm, d.Prime := by decide +kernel

theorem tdm (x : ℕ) (hx : x < 25600) : td SPm x = true ↔ x.Prime :=
  ⟨td_prime SPm 160 SPm_complete x (by omega), prime_td SPm SPm_prime x⟩

/-- The first 2789 primes. -/
def PT : List ℕ := (List.range 25302).filter fun x =>
  if x < 160 then td SPm x else Nat.beq (Nat.gcd x (Nat.factorial 159)) 1

theorem count_after (a x : ℕ) (ha : 0 < a) (h : Nat.nth Nat.Prime (a - 1) = x) :
    Nat.count Nat.Prime (x + 1) = a := by
  have hp : x.Prime := h ▸ Nat.prime_nth_prime (a - 1)
  rw [Nat.count_succ, if_pos hp, ← h, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

theorem seg_step (S : List ℕ) (V : ℕ) (hS : ∀ x, x < V → (td S x = true ↔ x.Prime)) (L : List ℕ)
    (hLV : ∀ t ∈ L, t < V) (a b f v0 : ℕ) (hab : a ≤ b) (hb : b ≤ L.length)
    (hprev : ∀ i < a, Nat.nth Nat.Prime i = L.getD i 0) (hv0 : Nat.count Nat.Prime v0 = a)
    (hw : walk S f v0 a a ((L.drop a).take (b - a)) = true) :
    ∀ i < b, Nat.nth Nat.Prime i = L.getD i 0 := by
  intro i hi
  rcases Nat.lt_or_ge i a with h | h
  · exact hprev i h
  · have hlen : ((L.drop a).take (b - a)).length = b - a := by
      simp only [List.length_take, List.length_drop]; omega
    have := walk_ok S V hS f v0 a a _ hw hv0.symm
      (fun t ht => hLV t (List.mem_of_mem_drop (List.mem_of_mem_take ht))) (i - a) (by omega)
    rw [show a + (i - a) = i by omega] at this
    rw [this, List.getD_eq_getElem _ _ (by omega)]
    simp only [List.getElem_take, List.getElem_drop]
    congr 1
    omega

def PT_w0 : walk SPm 2007 (0) 0 0 ((PT.drop 0).take 300) = true := by decide +kernel
def PT_w1 : walk SPm 2441 (PT.getD 299 0 + 1) 300 300 ((PT.drop 300).take 300) = true := by decide +kernel
def PT_w2 : walk SPm 2607 (PT.getD 599 0 + 1) 600 600 ((PT.drop 600).take 300) = true := by decide +kernel
def PT_w3 : walk SPm 2755 (PT.getD 899 0 + 1) 900 900 ((PT.drop 900).take 300) = true := by decide +kernel
def PT_w4 : walk SPm 2839 (PT.getD 1199 0 + 1) 1200 1200 ((PT.drop 1200).take 300) = true := by decide +kernel
def PT_w5 : walk SPm 2867 (PT.getD 1499 0 + 1) 1500 1500 ((PT.drop 1500).take 300) = true := by decide +kernel
def PT_w6 : walk SPm 2931 (PT.getD 1799 0 + 1) 1800 1800 ((PT.drop 1800).take 300) = true := by decide +kernel
def PT_w7 : walk SPm 3089 (PT.getD 2099 0 + 1) 2100 2100 ((PT.drop 2100).take 300) = true := by decide +kernel
def PT_w8 : walk SPm 2917 (PT.getD 2399 0 + 1) 2400 2400 ((PT.drop 2400).take 300) = true := by decide +kernel
def PT_w9 : walk SPm 1039 (PT.getD 2699 0 + 1) 2700 2700 ((PT.drop 2700).take 89) = true := by decide +kernel

theorem PT_lt : ∀ t ∈ PT, t < 25600 := by decide +kernel

theorem PT_len : PT.length = 2789 := by decide +kernel

theorem nth_PT (i : ℕ) (hi : i < 2789) : Nat.nth Nat.Prime i = PT.getD i 0 := by
  have h0 := seg_step SPm 25600 tdm PT PT_lt 0 300 2007 (0) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) (fun i hi => absurd hi (Nat.not_lt_zero i)) (Nat.count_zero _) PT_w0
  have h1 := seg_step SPm 25600 tdm PT PT_lt 300 600 2441 (PT.getD 299 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h0 (count_after 300 _ (by omega) (h0 299 (by omega))) PT_w1
  have h2 := seg_step SPm 25600 tdm PT PT_lt 600 900 2607 (PT.getD 599 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h1 (count_after 600 _ (by omega) (h1 599 (by omega))) PT_w2
  have h3 := seg_step SPm 25600 tdm PT PT_lt 900 1200 2755 (PT.getD 899 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h2 (count_after 900 _ (by omega) (h2 899 (by omega))) PT_w3
  have h4 := seg_step SPm 25600 tdm PT PT_lt 1200 1500 2839 (PT.getD 1199 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h3 (count_after 1200 _ (by omega) (h3 1199 (by omega))) PT_w4
  have h5 := seg_step SPm 25600 tdm PT PT_lt 1500 1800 2867 (PT.getD 1499 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h4 (count_after 1500 _ (by omega) (h4 1499 (by omega))) PT_w5
  have h6 := seg_step SPm 25600 tdm PT PT_lt 1800 2100 2931 (PT.getD 1799 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h5 (count_after 1800 _ (by omega) (h5 1799 (by omega))) PT_w6
  have h7 := seg_step SPm 25600 tdm PT PT_lt 2100 2400 3089 (PT.getD 2099 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h6 (count_after 2100 _ (by omega) (h6 2099 (by omega))) PT_w7
  have h8 := seg_step SPm 25600 tdm PT PT_lt 2400 2700 2917 (PT.getD 2399 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h7 (count_after 2400 _ (by omega) (h7 2399 (by omega))) PT_w8
  have h9 := seg_step SPm 25600 tdm PT PT_lt 2700 2789 1039 (PT.getD 2699 0 + 1) (by omega) (le_of_le_of_eq (by norm_num) PT_len.symm) h8 (count_after 2700 _ (by omega) (h8 2699 (by omega))) PT_w9
  exact h9 i hi

/-- Witnesses `k` for `n = 330, ..., 800`. -/
def W : List ℕ := [44, 276, 169, 30, 100, 248, 87, 78, 29, 101, 38, 12, 118, 99, 50, 68, 21, 6, 167, 103, 67, 8, 25, 37, 44, 197, 118, 105, 25, 274, 177, 74, 36, 24, 42, 299, 353, 35, 91, 70, 63, 90, 89, 82, 75, 37, 25, 181, 33, 74, 67, 51, 103, 96, 167, 99, 173, 90, 250, 33, 21, 92, 61, 249, 44, 84, 59, 68, 118, 18, 63, 33, 73, 103, 83, 18, 21, 93, 177, 16, 44, 78, 169, 70, 120, 97, 44, 240, 340, 58, 81, 96, 248, 107, 13, 78, 53, 86, 182, 12, 25, 58, 289, 103, 30, 12, 59, 101, 67, 82, 44, 29, 277, 74, 42, 90, 84, 91, 261, 27, 21, 105, 90, 241, 7, 258, 42, 173, 157, 6, 389, 25, 67, 115, 61, 44, 40, 164, 61, 48, 82, 99, 163, 109, 172, 42, 24, 78, 83, 76, 47, 94, 182, 76, 339, 68, 21, 62, 24, 109, 73, 68, 80, 33, 37, 99, 65, 64, 82, 36, 161, 243, 84, 21, 188, 42, 44, 79, 90, 21, 190, 37, 77, 66, 78, 237, 21, 21, 31, 25, 149, 48, 36, 42, 37, 96, 18, 95, 47, 77, 30, 235, 167, 35, 163, 50, 61, 103, 67, 74, 16, 44, 55, 25, 67, 48, 21, 109, 141, 99, 153, 76, 398, 42, 83, 250, 14, 25, 47, 239, 83, 13, 21, 95, 131, 38, 12, 33, 12, 48, 74, 38, 25, 177, 67, 64, 57, 11, 61, 239, 29, 107, 241, 44, 96, 14, 86, 42, 29, 12, 83, 13, 21, 21, 81, 21, 19, 181, 157, 74, 76, 167, 82, 7, 24, 42, 70, 6, 153, 64, 6, 4, 131, 109, 249, 14, 27, 36, 4, 12, 18, 96, 68, 62, 2, 76, 149, 73, 92, 18, 133, 21, 157, 67, 163, 54, 30, 6, 155, 177, 33, 12, 82, 2, 272, 32, 74, 29, 19, 109, 193, 72, 90, 272, 43, 30, 115, 77, 82, 272, 317, 30, 66, 144, 29, 69, 29, 72, 26, 26, 12, 21, 25, 25, 143, 224, 131, 6, 84, 25, 156, 48, 68, 44, 23, 14, 269, 38, 6, 52, 69, 12, 86, 20, 8, 67, 19, 8, 19, 2, 157, 18, 24, 48, 47, 251, 82, 16, 63, 25, 323, 83, 47, 6, 70, 14, 96, 138, 39, 75, 24, 14, 167, 33, 27, 83, 68, 25, 60, 64, 324, 46, 11, 59, 7, 72, 23, 63, 5, 109, 41, 16, 3, 67, 78, 75, 96, 59, 23, 57, 33, 20, 167, 4, 61, 77, 39, 181, 217, 21, 23, 6, 78, 181, 230, 21, 37, 238, 86, 14, 164, 55, 78, 77, 74, 114, 105, 28, 231, 56, 18, 6, 15, 30, 55, 61, 368, 210, 9, 14, 101, 21, 18, 8, 59, 14, 82, 26, 63, 40, 76]

def chk (n k : ℕ) : Bool :=
  0 < k && k < n && 0 < PT.getD (k - 1) 0 + Nat.totient (n - k) &&
    PT.getD (k - 1) 0 + Nat.totient (n - k) ≤ 2789 &&
    PT.getD (PT.getD (k - 1) 0 + Nat.totient (n - k) - 1) 0 + 6 < 25600 &&
    td SPm (PT.getD (k - 1) 0 + Nat.totient (n - k)) &&
    td SPm (PT.getD (PT.getD (k - 1) 0 + Nat.totient (n - k) - 1) 0 + 2) &&
    td SPm (PT.getD (PT.getD (k - 1) 0 + Nat.totient (n - k) - 1) 0 + 6)

def chk0 : ∀ i < 10, chk (330 + i) (W.getD (0 + i) 0) = true := by decide +kernel

def chk1 : ∀ i < 10, chk (340 + i) (W.getD (10 + i) 0) = true := by decide +kernel

def chk2 : ∀ i < 10, chk (350 + i) (W.getD (20 + i) 0) = true := by decide +kernel

def chk3 : ∀ i < 10, chk (360 + i) (W.getD (30 + i) 0) = true := by decide +kernel

def chk4 : ∀ i < 10, chk (370 + i) (W.getD (40 + i) 0) = true := by decide +kernel

def chk5 : ∀ i < 10, chk (380 + i) (W.getD (50 + i) 0) = true := by decide +kernel

def chk6 : ∀ i < 10, chk (390 + i) (W.getD (60 + i) 0) = true := by decide +kernel

def chk7 : ∀ i < 10, chk (400 + i) (W.getD (70 + i) 0) = true := by decide +kernel

def chk8 : ∀ i < 10, chk (410 + i) (W.getD (80 + i) 0) = true := by decide +kernel

def chk9 : ∀ i < 10, chk (420 + i) (W.getD (90 + i) 0) = true := by decide +kernel

def chk10 : ∀ i < 10, chk (430 + i) (W.getD (100 + i) 0) = true := by decide +kernel

def chk11 : ∀ i < 10, chk (440 + i) (W.getD (110 + i) 0) = true := by decide +kernel

def chk12 : ∀ i < 10, chk (450 + i) (W.getD (120 + i) 0) = true := by decide +kernel

def chk13 : ∀ i < 10, chk (460 + i) (W.getD (130 + i) 0) = true := by decide +kernel

def chk14 : ∀ i < 10, chk (470 + i) (W.getD (140 + i) 0) = true := by decide +kernel

def chk15 : ∀ i < 10, chk (480 + i) (W.getD (150 + i) 0) = true := by decide +kernel

def chk16 : ∀ i < 10, chk (490 + i) (W.getD (160 + i) 0) = true := by decide +kernel

def chk17 : ∀ i < 10, chk (500 + i) (W.getD (170 + i) 0) = true := by decide +kernel

def chk18 : ∀ i < 10, chk (510 + i) (W.getD (180 + i) 0) = true := by decide +kernel

def chk19 : ∀ i < 10, chk (520 + i) (W.getD (190 + i) 0) = true := by decide +kernel

def chk20 : ∀ i < 10, chk (530 + i) (W.getD (200 + i) 0) = true := by decide +kernel

def chk21 : ∀ i < 10, chk (540 + i) (W.getD (210 + i) 0) = true := by decide +kernel

def chk22 : ∀ i < 10, chk (550 + i) (W.getD (220 + i) 0) = true := by decide +kernel

def chk23 : ∀ i < 10, chk (560 + i) (W.getD (230 + i) 0) = true := by decide +kernel

def chk24 : ∀ i < 10, chk (570 + i) (W.getD (240 + i) 0) = true := by decide +kernel

def chk25 : ∀ i < 10, chk (580 + i) (W.getD (250 + i) 0) = true := by decide +kernel

def chk26 : ∀ i < 10, chk (590 + i) (W.getD (260 + i) 0) = true := by decide +kernel

def chk27 : ∀ i < 10, chk (600 + i) (W.getD (270 + i) 0) = true := by decide +kernel

def chk28 : ∀ i < 10, chk (610 + i) (W.getD (280 + i) 0) = true := by decide +kernel

def chk29 : ∀ i < 10, chk (620 + i) (W.getD (290 + i) 0) = true := by decide +kernel

def chk30 : ∀ i < 10, chk (630 + i) (W.getD (300 + i) 0) = true := by decide +kernel

def chk31 : ∀ i < 10, chk (640 + i) (W.getD (310 + i) 0) = true := by decide +kernel

def chk32 : ∀ i < 10, chk (650 + i) (W.getD (320 + i) 0) = true := by decide +kernel

def chk33 : ∀ i < 10, chk (660 + i) (W.getD (330 + i) 0) = true := by decide +kernel

def chk34 : ∀ i < 10, chk (670 + i) (W.getD (340 + i) 0) = true := by decide +kernel

def chk35 : ∀ i < 10, chk (680 + i) (W.getD (350 + i) 0) = true := by decide +kernel

def chk36 : ∀ i < 10, chk (690 + i) (W.getD (360 + i) 0) = true := by decide +kernel

def chk37 : ∀ i < 10, chk (700 + i) (W.getD (370 + i) 0) = true := by decide +kernel

def chk38 : ∀ i < 10, chk (710 + i) (W.getD (380 + i) 0) = true := by decide +kernel

def chk39 : ∀ i < 10, chk (720 + i) (W.getD (390 + i) 0) = true := by decide +kernel

def chk40 : ∀ i < 10, chk (730 + i) (W.getD (400 + i) 0) = true := by decide +kernel

def chk41 : ∀ i < 10, chk (740 + i) (W.getD (410 + i) 0) = true := by decide +kernel

def chk42 : ∀ i < 10, chk (750 + i) (W.getD (420 + i) 0) = true := by decide +kernel

def chk43 : ∀ i < 10, chk (760 + i) (W.getD (430 + i) 0) = true := by decide +kernel

def chk44 : ∀ i < 10, chk (770 + i) (W.getD (440 + i) 0) = true := by decide +kernel

def chk45 : ∀ i < 10, chk (780 + i) (W.getD (450 + i) 0) = true := by decide +kernel

def chk46 : ∀ i < 10, chk (790 + i) (W.getD (460 + i) 0) = true := by decide +kernel

def chk47 : ∀ i < 1, chk (800 + i) (W.getD (470 + i) 0) = true := by decide +kernel

theorem chk_all (n : ℕ) (h1 : 330 ≤ n) (h2 : n ≤ 800) : chk n (W.getD (n - 330) 0) = true := by
  have hc : (n - 330) / 10 < 48 := by omega
  generalize hK : (n - 330) / 10 = c at hc
  interval_cases c
  · have := chk0 (n - 330) (by omega)
    rwa [show 330 + (n - 330) = n by omega, show 0 + (n - 330) = n - 330 by omega] at this
  · have := chk1 (n - 340) (by omega)
    rwa [show 340 + (n - 340) = n by omega, show 10 + (n - 340) = n - 330 by omega] at this
  · have := chk2 (n - 350) (by omega)
    rwa [show 350 + (n - 350) = n by omega, show 20 + (n - 350) = n - 330 by omega] at this
  · have := chk3 (n - 360) (by omega)
    rwa [show 360 + (n - 360) = n by omega, show 30 + (n - 360) = n - 330 by omega] at this
  · have := chk4 (n - 370) (by omega)
    rwa [show 370 + (n - 370) = n by omega, show 40 + (n - 370) = n - 330 by omega] at this
  · have := chk5 (n - 380) (by omega)
    rwa [show 380 + (n - 380) = n by omega, show 50 + (n - 380) = n - 330 by omega] at this
  · have := chk6 (n - 390) (by omega)
    rwa [show 390 + (n - 390) = n by omega, show 60 + (n - 390) = n - 330 by omega] at this
  · have := chk7 (n - 400) (by omega)
    rwa [show 400 + (n - 400) = n by omega, show 70 + (n - 400) = n - 330 by omega] at this
  · have := chk8 (n - 410) (by omega)
    rwa [show 410 + (n - 410) = n by omega, show 80 + (n - 410) = n - 330 by omega] at this
  · have := chk9 (n - 420) (by omega)
    rwa [show 420 + (n - 420) = n by omega, show 90 + (n - 420) = n - 330 by omega] at this
  · have := chk10 (n - 430) (by omega)
    rwa [show 430 + (n - 430) = n by omega, show 100 + (n - 430) = n - 330 by omega] at this
  · have := chk11 (n - 440) (by omega)
    rwa [show 440 + (n - 440) = n by omega, show 110 + (n - 440) = n - 330 by omega] at this
  · have := chk12 (n - 450) (by omega)
    rwa [show 450 + (n - 450) = n by omega, show 120 + (n - 450) = n - 330 by omega] at this
  · have := chk13 (n - 460) (by omega)
    rwa [show 460 + (n - 460) = n by omega, show 130 + (n - 460) = n - 330 by omega] at this
  · have := chk14 (n - 470) (by omega)
    rwa [show 470 + (n - 470) = n by omega, show 140 + (n - 470) = n - 330 by omega] at this
  · have := chk15 (n - 480) (by omega)
    rwa [show 480 + (n - 480) = n by omega, show 150 + (n - 480) = n - 330 by omega] at this
  · have := chk16 (n - 490) (by omega)
    rwa [show 490 + (n - 490) = n by omega, show 160 + (n - 490) = n - 330 by omega] at this
  · have := chk17 (n - 500) (by omega)
    rwa [show 500 + (n - 500) = n by omega, show 170 + (n - 500) = n - 330 by omega] at this
  · have := chk18 (n - 510) (by omega)
    rwa [show 510 + (n - 510) = n by omega, show 180 + (n - 510) = n - 330 by omega] at this
  · have := chk19 (n - 520) (by omega)
    rwa [show 520 + (n - 520) = n by omega, show 190 + (n - 520) = n - 330 by omega] at this
  · have := chk20 (n - 530) (by omega)
    rwa [show 530 + (n - 530) = n by omega, show 200 + (n - 530) = n - 330 by omega] at this
  · have := chk21 (n - 540) (by omega)
    rwa [show 540 + (n - 540) = n by omega, show 210 + (n - 540) = n - 330 by omega] at this
  · have := chk22 (n - 550) (by omega)
    rwa [show 550 + (n - 550) = n by omega, show 220 + (n - 550) = n - 330 by omega] at this
  · have := chk23 (n - 560) (by omega)
    rwa [show 560 + (n - 560) = n by omega, show 230 + (n - 560) = n - 330 by omega] at this
  · have := chk24 (n - 570) (by omega)
    rwa [show 570 + (n - 570) = n by omega, show 240 + (n - 570) = n - 330 by omega] at this
  · have := chk25 (n - 580) (by omega)
    rwa [show 580 + (n - 580) = n by omega, show 250 + (n - 580) = n - 330 by omega] at this
  · have := chk26 (n - 590) (by omega)
    rwa [show 590 + (n - 590) = n by omega, show 260 + (n - 590) = n - 330 by omega] at this
  · have := chk27 (n - 600) (by omega)
    rwa [show 600 + (n - 600) = n by omega, show 270 + (n - 600) = n - 330 by omega] at this
  · have := chk28 (n - 610) (by omega)
    rwa [show 610 + (n - 610) = n by omega, show 280 + (n - 610) = n - 330 by omega] at this
  · have := chk29 (n - 620) (by omega)
    rwa [show 620 + (n - 620) = n by omega, show 290 + (n - 620) = n - 330 by omega] at this
  · have := chk30 (n - 630) (by omega)
    rwa [show 630 + (n - 630) = n by omega, show 300 + (n - 630) = n - 330 by omega] at this
  · have := chk31 (n - 640) (by omega)
    rwa [show 640 + (n - 640) = n by omega, show 310 + (n - 640) = n - 330 by omega] at this
  · have := chk32 (n - 650) (by omega)
    rwa [show 650 + (n - 650) = n by omega, show 320 + (n - 650) = n - 330 by omega] at this
  · have := chk33 (n - 660) (by omega)
    rwa [show 660 + (n - 660) = n by omega, show 330 + (n - 660) = n - 330 by omega] at this
  · have := chk34 (n - 670) (by omega)
    rwa [show 670 + (n - 670) = n by omega, show 340 + (n - 670) = n - 330 by omega] at this
  · have := chk35 (n - 680) (by omega)
    rwa [show 680 + (n - 680) = n by omega, show 350 + (n - 680) = n - 330 by omega] at this
  · have := chk36 (n - 690) (by omega)
    rwa [show 690 + (n - 690) = n by omega, show 360 + (n - 690) = n - 330 by omega] at this
  · have := chk37 (n - 700) (by omega)
    rwa [show 700 + (n - 700) = n by omega, show 370 + (n - 700) = n - 330 by omega] at this
  · have := chk38 (n - 710) (by omega)
    rwa [show 710 + (n - 710) = n by omega, show 380 + (n - 710) = n - 330 by omega] at this
  · have := chk39 (n - 720) (by omega)
    rwa [show 720 + (n - 720) = n by omega, show 390 + (n - 720) = n - 330 by omega] at this
  · have := chk40 (n - 730) (by omega)
    rwa [show 730 + (n - 730) = n by omega, show 400 + (n - 730) = n - 330 by omega] at this
  · have := chk41 (n - 740) (by omega)
    rwa [show 740 + (n - 740) = n by omega, show 410 + (n - 740) = n - 330 by omega] at this
  · have := chk42 (n - 750) (by omega)
    rwa [show 750 + (n - 750) = n by omega, show 420 + (n - 750) = n - 330 by omega] at this
  · have := chk43 (n - 760) (by omega)
    rwa [show 760 + (n - 760) = n by omega, show 430 + (n - 760) = n - 330 by omega] at this
  · have := chk44 (n - 770) (by omega)
    rwa [show 770 + (n - 770) = n by omega, show 440 + (n - 770) = n - 330 by omega] at this
  · have := chk45 (n - 780) (by omega)
    rwa [show 780 + (n - 780) = n by omega, show 450 + (n - 780) = n - 330 by omega] at this
  · have := chk46 (n - 790) (by omega)
    rwa [show 790 + (n - 790) = n by omega, show 460 + (n - 790) = n - 330 by omega] at this
  · have := chk47 (n - 800) (by omega)
    rwa [show 800 + (n - 800) = n by omega, show 470 + (n - 800) = n - 330 by omega] at this

end OMA.P_oeis_a236472_R1_H1

theorem OMA.solution : OMA.R_oeis_a236472_R1.H1 := by
  intro n h1 h2
  have h := OMA.P_oeis_a236472_R1_H1.chk_all n h1 h2
  generalize OMA.P_oeis_a236472_R1_H1.W.getD (n - 330) 0 = k at h
  simp only [OMA.P_oeis_a236472_R1_H1.chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hp0⟩, hp⟩, hb⟩, hp1⟩, hp2⟩, hp3⟩ := h
  have e1 := OMA.P_oeis_a236472_R1_H1.nth_PT (k - 1) (by omega)
  refine ⟨k, _, hk0, hkn, rfl, ?_, ?_, ?_⟩
  · rw [e1]
    exact (OMA.P_oeis_a236472_R1_H1.tdm _ (by omega)).mp hp1
  · rw [e1, OMA.P_oeis_a236472_R1_H1.nth_PT _ (by omega)]
    exact (OMA.P_oeis_a236472_R1_H1.tdm _ (by omega)).mp hp2
  · rw [e1, OMA.P_oeis_a236472_R1_H1.nth_PT _ (by omega)]
    exact (OMA.P_oeis_a236472_R1_H1.tdm _ hb).mp hp3
