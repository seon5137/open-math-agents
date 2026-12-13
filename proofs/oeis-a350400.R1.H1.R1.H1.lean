import OMAReductions.R_oeis_a350400_R1_H1_R1

/-! Prime sieve adapted from the merged A350399 H1 proof by LordMike (KT_Tools). -/
namespace A350400Certificate

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr

theorem testBit_eq_shift (M i : ℕ) : M.testBit i = decide (Nat.mod (Nat.shiftRight M i) 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  rfl


def primeBit (mask i : ℕ) : Bool :=
  Nat.blt 1 i && Nat.beq (Nat.mod (Nat.shiftRight mask i) 2) 0

theorem primeBit_spec {N B : ℕ} {L : List ℕ} (ok : sieveOK N B L = true)
    {i : ℕ} (hi : i < N) : primeBit (cm N L) i = true ↔ i.Prime := by
  simp only [primeBit, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  constructor
  · rintro ⟨hl, hbit⟩
    apply (sieve_spec N B L ok i hl hi).1
    rw [testBit_eq_shift, hbit]
    decide
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    have hb := (sieve_spec N B L ok i hp.two_le hi).2 hp
    rw [testBit_eq_shift] at hb
    have hb' := of_decide_eq_false hb
    change Nat.shiftRight (cm N L) i % 2 ≠ 1 at hb'
    change Nat.shiftRight (cm N L) i % 2 = 0
    have hmod := Nat.mod_lt (Nat.shiftRight (cm N L) i) (by decide : 0 < 2)
    omega

def count (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => count test n + (if test n then 1 else 0)

theorem count_eq_card (test : ℕ → Bool) (n : ℕ) :
    count test n = ((Finset.range n).filter (fun i => test i = true)).card := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : test n = true
    · simp [h, Finset.card_insert_of_notMem, Finset.mem_filter]
    · simp [h]

def residueTest (mask k p : ℕ) : Bool :=
  primeBit mask p && primeBit mask (2 * k - p) && primeBit mask (p * (2 * k - p) % (2 * k))

theorem count_split (test : ℕ → Bool) (lo len : ℕ) :
    count test (lo + len) = count test lo + count (fun i => test (lo + i)) len := by
  induction len with
  | zero => simp [count]
  | succ len ih => rw [Nat.add_succ, count, count, ih, Nat.add_assoc]

theorem count_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = g i) :
    count f n = count g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count, h n (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

theorem count_eq_countP (test : ℕ → Bool) (lo len : ℕ) :
    count (fun i => test (lo + i)) len = (List.range' lo len).countP test := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [count, List.range'_1_concat, List.countP_append, ← ih]
    cases h : test (lo + len) <;> simp [h]

def afterPrime (mask k p : ℕ) : Bool :=
  Nat.ble p k && primeBit mask (2 * k - p) && primeBit mask (p * (2 * k - p) % (2 * k))

def boundedResidueTest (mask k p : ℕ) : Bool :=
  afterPrime mask k p && primeBit mask p

theorem count_prime_block {mask k lo len : ℕ} {primes : List ℕ}
    (cover : (List.range' lo len).filter (primeBit mask) = primes) :
    count (fun i => boundedResidueTest mask k (lo + i)) len =
      primes.countP (afterPrime mask k) := by
  rw [count_eq_countP, ← cover, List.countP_filter]
  rfl

theorem count_bounded_residue (mask k bound : ℕ) (h : k + 1 ≤ bound) :
    count (boundedResidueTest mask k) bound = count (residueTest mask k) (k + 1) := by
  rw [show bound = k + 1 + (bound - (k + 1)) by omega, count_split]
  have hl : count (boundedResidueTest mask k) (k + 1) = count (residueTest mask k) (k + 1) := by
    apply count_congr
    intro p hp
    have hpk : Nat.ble p k = true := Nat.ble_eq.mpr (by omega)
    simp only [boundedResidueTest, afterPrime, hpk, Bool.true_and, residueTest]
    ac_rfl
  have hr : count (fun i => boundedResidueTest mask k (k + 1 + i)) (bound - (k + 1)) = 0 := by
    have hz (n : ℕ) : count (fun _ => false) n = 0 := by
      induction n <;> simp_all [count]
    rw [← hz (bound - (k + 1))]
    apply count_congr
    intro i _
    have hpk : Nat.ble (k + 1 + i) k = false := by
      cases hb : Nat.ble (k + 1 + i) k
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    simp [boundedResidueTest, afterPrime, hpk]
  rw [hl, hr, Nat.add_zero]

def blockCounts (mask k : ℕ) (blocks : ℕ → List ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockCounts mask k blocks n + (blocks n).countP (afterPrime mask k)

theorem blockCounts_eq {mask k width : ℕ} {blocks : ℕ → List ℕ} (n : ℕ)
    (cover : ∀ i < n, (List.range' (i * width) width).filter (primeBit mask) = blocks i) :
    blockCounts mask k blocks n = count (boundedResidueTest mask k) (n * width) := by
  induction n with
  | zero => simp [blockCounts, count]
  | succ n ih =>
    rw [blockCounts, ih (fun i hi => cover i (by omega)), Nat.succ_mul, count_split,
      count_prime_block (cover n (Nat.lt_succ_self _))]

theorem count_eq_b {N B : ℕ} {L : List ℕ} (ok : sieveOK N B L = true)
    {k : ℕ} (hk : 0 < k) (hN : 2 * k < N) :
    count (residueTest (cm N L) k) (k + 1) = OMA.S_oeis_a350400.b k := by
  rw [count_eq_card, OMA.S_oeis_a350400.b]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro hp
  simp only [residueTest, Bool.and_eq_true,
    primeBit_spec ok (show p < N by omega),
    primeBit_spec ok (show 2 * k - p < N by omega),
    primeBit_spec ok ((Nat.mod_lt _ (by omega : 0 < 2 * k)).trans hN)]
  tauto

def witnessOK (N mask width size : ℕ) (blocks : ℕ → List ℕ) (n k : ℕ) : Bool :=
  let used := k / width + 1
  (Nat.blt 0 k && Nat.blt (2 * k) N && Nat.ble used size) &&
    Nat.beq (blockCounts mask k blocks used) n

theorem witnessOK_sound {N B width size : ℕ} {L : List ℕ} {blocks : ℕ → List ℕ}
    (ok : sieveOK N B L = true) (hwidth : 0 < width)
    (cover : ∀ i < size, (List.range' (i * width) width).filter (primeBit (cm N L)) = blocks i)
    {n k : ℕ} (check : witnessOK N (cm N L) width size blocks n k = true) :
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a350400.b k = n := by
  simp only [witnessOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at check
  obtain ⟨⟨⟨hk, hN⟩, hsize⟩, hcount⟩ := check
  have hbound : k + 1 ≤ (k / width + 1) * width := by
    rw [Nat.add_mul, one_mul]
    have hmod := Nat.mod_add_div k width
    have hlt := Nat.mod_lt k hwidth
    rw [Nat.mul_comm width] at hmod
    omega
  rw [blockCounts_eq _ (fun i hi => cover i (hi.trans_le hsize)),
    count_bounded_residue _ _ _ hbound] at hcount
  exact ⟨k, hk, (count_eq_b ok hk hN).symm.trans hcount⟩

end A350400Certificate

open A350400Certificate

private def primeFactors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
private def mask : ℕ := cm 86881 primeFactors
private theorem sieveChecked : sieveOK 86881 294 primeFactors = true := by decide +kernel

private def batchOK (mask start len : ℕ) (ks : Array ℕ) : Bool :=
  allBelow (fun i => witnessOK 86881 mask 4096 11
    (fun j => (List.range' (j * 4096) 4096).filter (primeBit mask)) (start + i) ks[i]!) len

private theorem batch_sound {start len : ℕ} {ks : Array ℕ}
    (check : withVal mask (fun m => batchOK m start len ks) = true)
    (n : ℕ) (hl : start ≤ n) (hu : n < start + len) :
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a350400.b k = n := by
  rw [withVal_eq, batchOK, allBelow_spec] at check
  have h := check (n - start) (by omega)
  rw [Nat.add_sub_of_le hl] at h
  exact witnessOK_sound sieveChecked (by decide) (fun _ _ => rfl) h

private def witnessBatch0 : Array ℕ := #[1, 3, 7, 11, 21, 24, 30, 60, 42, 45, 63, 75, 90, 135, 147, 198]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked0 : withVal mask (fun m => batchOK m 0 16 witnessBatch0) = true := by
  decide +kernel

private def witnessBatch1 : Array ℕ := #[165, 105, 252, 264, 180, 399, 513, 375, 270, 210, 330, 405, 654, 255, 315, 345]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked1 : withVal mask (fun m => batchOK m 16 16 witnessBatch1) = true := by
  decide +kernel

private def witnessBatch2 : Array ℕ := #[465, 480, 570, 555, 390, 1020, 675, 798, 777, 1110, 900, 660, 585, 525, 855, 825]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked2 : withVal mask (fun m => batchOK m 32 16 witnessBatch2) = true := by
  decide +kernel

private def witnessBatch3 : Array ℕ := #[960, 630, 924, 735, 1419, 1305, 840, 975, 780, 1350, 945, 1050, 1500, 1260, 1845, 1665]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked3 : withVal mask (fun m => batchOK m 48 16 witnessBatch3) = true := by
  decide +kernel

private def witnessBatch4 : Array ℕ := #[2451, 2016, 2226, 1320, 2010, 2220, 1710, 1560, 1830, 2055, 1770, 1470, 1650, 1848, 1155, 2190]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked4 : withVal mask (fun m => batchOK m 64 16 witnessBatch4) = true := by
  decide +kernel

private def witnessBatch5 : Array ℕ := #[2070, 1575, 1785, 2505, 2370, 2490, 1980, 2685, 3345, 1365, 2955, 2100, 2880, 2745, 2475, 3654]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked5 : withVal mask (fun m => batchOK m 80 16 witnessBatch5) = true := by
  decide +kernel

private def witnessBatch6 : Array ℕ := #[1890, 2772, 2640, 3105, 2850, 3405, 3240, 1995, 2820, 2205, 4158, 3549, 3195, 2415, 3855, 2520]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked6 : withVal mask (fun m => batchOK m 96 16 witnessBatch6) = true := by
  decide +kernel

private def witnessBatch7 : Array ℕ := #[4260, 2145, 3420, 2970, 4440, 4605, 3300, 4140, 2805, 4800, 2835, 4380, 3003, 5295, 3630, 2625]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked7 : withVal mask (fun m => batchOK m 112 16 witnessBatch7) = true := by
  decide +kernel

private def witnessBatch8 : Array ℕ := #[5082, 5430, 3540, 5955, 2310, 2730, 5175, 3705, 3780, 5025, 4290, 5070, 4875, 3795, 5310, 5820]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked8 : withVal mask (fun m => batchOK m 128 16 witnessBatch8) = true := by
  decide +kernel

private def witnessBatch9 : Array ℕ := #[7182, 6180, 3885, 6150, 3255, 3045, 3360, 6135, 4845, 3570, 6660, 5865, 4410, 5655, 6900, 3990]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked9 : withVal mask (fun m => batchOK m 144 16 witnessBatch9) = true := by
  decide +kernel

private def witnessBatch10 : Array ℕ := #[4485, 3675, 7050, 6960, 4200, 5940, 4095, 6975, 7170, 4515, 8145, 6783, 7260, 6375, 5145, 6195]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked10 : withVal mask (fun m => batchOK m 160 16 witnessBatch10) = true := by
  decide +kernel

private def witnessBatch11 : Array ℕ := #[6885, 7215, 4935, 8100, 3465, 7920, 6630, 8685, 9585, 5040, 7845, 8130, 4620, 5565, 9360, 5670]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked11 : withVal mask (fun m => batchOK m 176 16 witnessBatch11) = true := by
  decide +kernel

private def witnessBatch12 : Array ℕ := #[7695, 7425, 5355, 7905, 7995, 7095, 6555, 6405, 4830, 6300, 7410, 6435, 10374, 5460, 6090, 9780]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked12 : withVal mask (fun m => batchOK m 192 16 witnessBatch12) = true := by
  decide +kernel

private def witnessBatch13 : Array ℕ := #[6615, 7875, 9315, 8250, 11070, 9735, 10695, 7590, 7035, 9165, 10410, 7854, 10005, 10200, 12030, 12195]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked13 : withVal mask (fun m => batchOK m 208 16 witnessBatch13) = true := by
  decide +kernel

private def witnessBatch14 : Array ℕ := #[7350, 8970, 10545, 7455, 10335, 10755, 7560, 11400, 7770, 11850, 11571, 9900, 5775, 8505, 6825, 8580]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked14 : withVal mask (fun m => batchOK m 224 16 witnessBatch14) = true := by
  decide +kernel

private def witnessBatch15 : Array ℕ := #[10455, 6510, 7245, 8820, 8415, 14448, 11790, 10230, 8190, 10620, 10080, 9690, 13275, 10890, 8400, 10500]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked15 : withVal mask (fun m => batchOK m 240 16 witnessBatch15) = true := by
  decide +kernel

private def witnessBatch16 : Array ℕ := #[7980, 13560, 16560, 9450, 11685, 9660, 8715, 13365, 16107, 12255, 11220, 12090, 16395, 12210, 9135, 8610]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked16 : withVal mask (fun m => batchOK m 256 16 witnessBatch16) = true := by
  decide +kernel

private def witnessBatch17 : Array ℕ := #[7140, 13923, 11130, 13260, 15477, 16926, 14325, 11655, 6930, 14460, 10725, 13200, 12825, 13065, 15870, 10185]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked17 : withVal mask (fun m => batchOK m 272 16 witnessBatch17) = true := by
  decide +kernel

private def witnessBatch18 : Array ℕ := #[13515, 13110, 9870, 18540, 14520, 14625, 11340, 14820, 10815, 8925, 11760, 18960, 16470, 12870, 16500, 16320]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked18 : withVal mask (fun m => batchOK m 288 16 witnessBatch18) = true := by
  decide +kernel

private def witnessBatch19 : Array ℕ := #[19035, 16935, 14685, 16653, 15834, 9555, 12810, 12390, 13230, 11865, 8085, 15345, 13455, 17355, 12600, 14430]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked19 : withVal mask (fun m => batchOK m 304 16 witnessBatch19) = true := by
  decide +kernel

private def witnessBatch20 : Array ℕ := #[13440, 20340, 17820, 10710, 12180, 18942, 19350, 12075, 14790, 20328, 14595, 17940, 9240, 13125, 21015, 15435]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked20 : withVal mask (fun m => batchOK m 320 16 witnessBatch20) = true := by
  decide +kernel

private def witnessBatch21 : Array ℕ := #[20880, 13020, 18018, 18660, 18315, 13755, 16665, 12915, 18105, 15675, 20145, 15855, 14385, 19470, 11550, 17160]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked21 : withVal mask (fun m => batchOK m 336 16 witnessBatch21) = true := by
  decide +kernel

private def witnessBatch22 : Array ℕ := #[19695, 17595, 15330, 14175, 18915, 23025, 10395, 12285, 20010, 21714, 13545, 12495, 20130, 16590, 20805, 22638]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked22 : withVal mask (fun m => batchOK m 352 16 witnessBatch22) = true := by
  decide +kernel

private def witnessBatch23 : Array ℕ := #[13860, 21255, 11970, 14490, 22080, 20670, 24420, 17010, 24330, 15645, 16695, 19665, 15750, 13650, 15225, 16485]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked23 : withVal mask (fun m => batchOK m 368 16 witnessBatch23) = true := by
  decide +kernel

private def witnessBatch24 : Array ℕ := #[12705, 13965, 25125, 17535, 14070, 20265, 20955, 19380, 19305, 25215, 16380, 18690, 18375, 24840, 25485, 27531]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked24 : withVal mask (fun m => batchOK m 384 16 witnessBatch24) = true := by
  decide +kernel

private def witnessBatch25 : Array ℕ := #[27480, 23985, 16905, 19965, 20625, 24765, 17430, 17640, 22185, 18165, 27330, 19215, 21285, 22275, 20685, 19530]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked25 : withVal mask (fun m => batchOK m 400 16 witnessBatch25) = true := by
  decide +kernel

private def witnessBatch26 : Array ℕ := #[18900, 16065, 25500, 18585, 23805, 15960, 26790, 19425, 24375, 14280, 20370, 22050, 23970, 18795, 28830, 24795]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked26 : withVal mask (fun m => batchOK m 416 16 witnessBatch26) = true := by
  decide +kernel

private def witnessBatch27 : Array ℕ := #[22605, 22935, 18810, 17220, 20895, 17325, 17955, 29220, 23460, 22770, 27540, 31995, 16170, 17850, 36057, 31410]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked27 : withVal mask (fun m => batchOK m 432 16 witnessBatch27) = true := by
  decide +kernel

private def witnessBatch28 : Array ℕ := #[20160, 26130, 29055, 20580, 22440, 25545, 29355, 26235, 26715, 22890, 33525, 21630, 25905, 35370, 26400, 31122]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked28 : withVal mask (fun m => batchOK m 448 16 witnessBatch28) = true := by
  decide +kernel

private def witnessBatch29 : Array ℕ := #[19110, 26265, 22365, 27495, 21210, 29370, 28545, 18060, 31755, 22470, 24360, 17745, 24885, 25725, 19950, 19320]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked29 : withVal mask (fun m => batchOK m 464 16 witnessBatch29) = true := by
  decide +kernel

private def witnessBatch30 : Array ℕ := #[21525, 31200, 29670, 21105, 23520, 23835, 21735, 25740, 28470, 23310, 31785, 22785, 22260, 24045, 21315, 29040]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked30 : withVal mask (fun m => batchOK m 480 16 witnessBatch30) = true := by
  decide +kernel

private def witnessBatch31 : Array ℕ := #[30090, 31416, 37935, 22680, 32640, 32085, 35445, 18480, 20475, 29250, 28275, 23100, 15015, 28710, 37860, 29325]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked31 : withVal mask (fun m => batchOK m 496 16 witnessBatch31) = true := by
  decide +kernel

private def witnessBatch32 : Array ℕ := #[33405, 26670, 23625, 31005, 27885, 37515, 25200, 32505, 28140, 24780, 25305, 37653, 40695, 20790, 31020, 24675]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked32 : withVal mask (fun m => batchOK m 512 16 witnessBatch32) = true := by
  decide +kernel

private def witnessBatch33 : Array ℕ := #[34515, 28035, 25095, 27825, 25830, 40875, 24150, 26250, 34815, 29070, 43440, 40035, 30360, 27615, 39150, 28455]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked33 : withVal mask (fun m => batchOK m 528 16 witnessBatch33) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a350400_R1_H1_R1.H1 := by
  intro n hn
  obtain ⟨j, hjl, hju, hl, hu⟩ :
      ∃ j : ℕ, 0 ≤ j ∧ j ≤ 33 ∧ j * 16 ≤ n ∧ n < (j + 1) * 16 :=
    ⟨n / 16, by omega, by omega, by omega, by omega⟩
  interval_cases j
  · exact batch_sound checked0 n (by omega) (by omega)
  · exact batch_sound checked1 n (by omega) (by omega)
  · exact batch_sound checked2 n (by omega) (by omega)
  · exact batch_sound checked3 n (by omega) (by omega)
  · exact batch_sound checked4 n (by omega) (by omega)
  · exact batch_sound checked5 n (by omega) (by omega)
  · exact batch_sound checked6 n (by omega) (by omega)
  · exact batch_sound checked7 n (by omega) (by omega)
  · exact batch_sound checked8 n (by omega) (by omega)
  · exact batch_sound checked9 n (by omega) (by omega)
  · exact batch_sound checked10 n (by omega) (by omega)
  · exact batch_sound checked11 n (by omega) (by omega)
  · exact batch_sound checked12 n (by omega) (by omega)
  · exact batch_sound checked13 n (by omega) (by omega)
  · exact batch_sound checked14 n (by omega) (by omega)
  · exact batch_sound checked15 n (by omega) (by omega)
  · exact batch_sound checked16 n (by omega) (by omega)
  · exact batch_sound checked17 n (by omega) (by omega)
  · exact batch_sound checked18 n (by omega) (by omega)
  · exact batch_sound checked19 n (by omega) (by omega)
  · exact batch_sound checked20 n (by omega) (by omega)
  · exact batch_sound checked21 n (by omega) (by omega)
  · exact batch_sound checked22 n (by omega) (by omega)
  · exact batch_sound checked23 n (by omega) (by omega)
  · exact batch_sound checked24 n (by omega) (by omega)
  · exact batch_sound checked25 n (by omega) (by omega)
  · exact batch_sound checked26 n (by omega) (by omega)
  · exact batch_sound checked27 n (by omega) (by omega)
  · exact batch_sound checked28 n (by omega) (by omega)
  · exact batch_sound checked29 n (by omega) (by omega)
  · exact batch_sound checked30 n (by omega) (by omega)
  · exact batch_sound checked31 n (by omega) (by omega)
  · exact batch_sound checked32 n (by omega) (by omega)
  · exact batch_sound checked33 n (by omega) (by omega)
