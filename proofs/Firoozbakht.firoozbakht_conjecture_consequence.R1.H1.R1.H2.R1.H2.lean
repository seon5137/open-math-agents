import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H2_R1
import Mathlib
open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H2_R1 (middleRows_data chunk035_data chunk036_data chunk037_data chunk038_data chunk039_data chunk040_data chunk041_data chunk042_data chunk043_data chunk044_data chunk045_data chunk046_data chunk047_data chunk048_data chunk049_data chunk050_data chunk051_data chunk052_data chunk053_data chunk054_data chunk055_data chunk056_data chunk057_data chunk058_data chunk059_data chunk060_data chunk061_data chunk062_data chunk063_data chunk064_data chunk065_data chunk066_data chunk067_data chunk068_data chunk069_data)

/-! A bitmap for a bounded arithmetic progression. -/
namespace OMA.PrimeProgression

abbrev Bit (word i : ℕ) := word.testBit i = true

def repeatMarks (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, k =>
      if k = 0 then 0 else
        let h := k/2
        let lower := repeatMarks p d h
        let upper := lower <<< (p*h)
        let extra := if k%2 = 1 then 1 <<< (p*(2*h)) else 0
        lower ||| (upper ||| extra)

private theorem or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by simp [Bit]

private theorem shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i-s) := by simp [Bit]

private theorem one_mark {s i : ℕ} : Bit (1 <<< s) i ↔ i = s := by
  rw [shift_bit]
  by_cases h : s ≤ i
  · simp only [h, true_and, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [h]
    omega

theorem repeatMarks_bit (p d k i : ℕ) (hk : k < 2^d) :
    Bit (repeatMarks p d k) i ↔ ∃ j < k, i = p*j := by
  induction d generalizing k i with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp [Bit, repeatMarks]
  | succ d ih =>
    by_cases hz : k = 0
    · subst k; simp [repeatMarks, Bit]
    rw [repeatMarks, if_neg hz]
    dsimp only
    have hd : k/2 < 2^d := by rw [Nat.pow_succ] at hk; omega
    rw [or_bit, or_bit, shift_bit, ih (k/2) i hd]
    have sec : Bit (repeatMarks p d (k/2)) (i-p*(k/2)) ↔
        ∃ j < k/2, i-p*(k/2) = p*j := ih _ _ hd
    rw [sec]
    constructor
    · rintro (⟨j, hj, eq⟩ | (⟨hle, j, hj, hq⟩ | tail))
      · exact ⟨j, by omega, eq⟩
      · refine ⟨k/2+j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
      · by_cases h : k%2 = 1
        · rw [if_pos h, one_mark] at tail
          exact ⟨2*(k/2), by omega, tail⟩
        · rw [if_neg h] at tail
          simp [Bit] at tail
    · rintro ⟨j,hj,rfl⟩
      by_cases hj' : j < k/2
      · exact Or.inl ⟨j,hj',rfl⟩
      · right
        by_cases hhigh : j < 2*(k/2)
        · left
          exact ⟨Nat.mul_le_mul_left p (by omega), j-k/2, by omega, (Nat.mul_sub p j (k/2)).symm⟩
        · right
          have h0 : k%2 = 1 := by omega
          have h1 : j = 2*(k/2) := by omega
          rw [if_pos h0, one_mark, h1]

def firstOffset (p base : ℕ) : ℕ :=
  p*p/2 + p*((base-p*p/2 +(p-1))/p) - base

def primeMarks (p depth base width : ℕ) : ℕ :=
  let offset := firstOffset p base
  if offset < width then
    repeatMarks p depth (1+(width-1-offset)/p) <<< offset
  else 0

def composite (ps : List ℕ) (depth base width : ℕ) : ℕ :=
  ps.foldr (fun p mask => primeMarks p depth base width ||| mask)
    (if base=0 then 1 else 0)

private theorem mark_contains {p d base width i j : ℕ} (hp : 0 < p)
    (hw : width < 2^d) (hi : i < width)
    (hj : base+i = p*p/2 + p*j) : Bit (primeMarks p d base width) i := by
  let start := p*p/2
  let need := base-start
  let q := (need+(p-1))/p
  change base+i = start+p*j at hj
  have hbase : base ≤ start+p*q := by
    have hmod := Nat.mod_lt (need+(p-1)) hp
    have hdiv := Nat.div_add_mod (need+(p-1)) p
    change p*q+(need+(p-1))%p=need+(p-1) at hdiv
    dsimp [need] at hdiv hmod
    omega
  have hq : q ≤ j := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul, Nat.mul_comm j p]
    dsimp [need]
    omega
  let t := j-q
  let offset := firstOffset p base
  have ht : p*t = p*j-p*q := Nat.mul_sub p j q
  have hoff : offset = start+p*q-base := rfl
  have he : i = offset+p*t := by
    rw [ht,hoff]
    have hmul := Nat.mul_le_mul_left p hq
    omega
  have hinside : offset < width := by omega
  have hcount : t < 1+(width-1-offset)/p := by
    have hm : p*t ≤ width-1-offset := by omega
    have hdiv := (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hm : t*p ≤ width-1-offset)
    omega
  have hdepth : 1+(width-1-offset)/p < 2^d := by
    have hd := Nat.div_le_self (width-1-offset) p
    omega
  unfold primeMarks
  rw [if_pos hinside, shift_bit]
  refine ⟨by omega, (repeatMarks_bit _ _ _ _ hdepth).mpr ⟨t,hcount,?_⟩⟩
  omega

private theorem marked_if_mem {ps : List ℕ} {p depth base width i : ℕ}
    (hp : p ∈ ps) (hm : Bit (primeMarks p depth base width) i) :
    Bit (composite ps depth base width) i := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    change Bit (primeMarks q depth base width ||| composite ps depth base width) i
    rw [or_bit]
    rcases List.mem_cons.mp hp with rfl|h
    · exact Or.inl hm
    · exact Or.inr (ih h)

private theorem unit_marked (ps : List ℕ) (depth width : ℕ) :
    Bit (composite ps depth 0 width) 0 := by
  induction ps with
  | nil => simp [composite, Bit]
  | cons p ps ih =>
    change Bit (primeMarks p depth 0 width ||| composite ps depth 0 width) 0
    exact or_bit.mpr (Or.inr ih)

private theorem odd_factor {p q x : ℕ} (he : x=p*q) (odd : x%2=1) :
    p%2=1 ∧ q%2=1 := by
  rw [he, Nat.mul_mod] at odd
  have hp := Nat.mod_lt p (by decide : 0<2)
  have hq := Nat.mod_lt q (by decide : 0<2)
  have notp : p%2≠0 := by intro h; simp [h] at odd
  have notq : q%2≠0 := by intro h; simp [h] at odd
  omega

theorem unmarked_prime {ps : List ℕ} {bound depth base width i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hwidth : width < 2^depth) (hi : i<width)
    (hxbound : 2*(base+i)+1 < (bound+1)^2)
    (hx : (composite ps depth base width).testBit i = false) :
    (2*(base+i)+1).Prime := by
  let x := 2*(base+i)+1
  have hpos : 0<x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hb : base=0 := by dsimp [x] at eq; omega
    have hz : i=0 := by dsimp [x] at eq; omega
    rw [hb,hz] at hx
    have hu := unit_marked ps depth width
    change (composite ps depth 0 width).testBit 0 = true at hu
    rw [hx] at hu
    contradiction
  by_contra notPrime
  let p := x.minFac
  have prime : p.Prime := Nat.minFac_prime hn
  have sq : p^2 ≤ x := Nat.minFac_sq_le_self hpos notPrime
  have small : p ≤ bound := by
    by_contra! h
    have hs : (bound+1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    change x < (bound+1)^2 at hxbound
    omega
  obtain ⟨q, eq⟩ := Nat.minFac_dvd x
  change x = p*q at eq
  have odd : x%2=1 := by dsimp [x]; omega
  obtain ⟨op, oq⟩ := odd_factor eq odd
  have hp := prime.pos
  have order : p ≤ q := by
    rw [eq, pow_two] at sq
    exact Nat.le_of_mul_le_mul_left sq hp
  let j := (q-p)/2
  have qp : q=p+2*j := by dsimp [j]; omega
  have mul : p*q = p*p + 2*(p*j) := by rw [qp]; ring
  have oddSquare : (p*p)%2=1 := by rw [Nat.mul_mod,op]
  have hline : base+i = p*p/2+p*j := by dsimp [x] at eq; omega
  have hh := marked_if_mem (complete p small prime op) (mark_contains hp hwidth hi hline)
  change (composite ps depth base width).testBit i = true at hh
  rw [hx] at hh
  contradiction

end OMA.PrimeProgression

namespace OMA.PrimePopulation

def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private theorem divide (left right word : ℕ) :
    population (left+right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private theorem crop (width word : ℕ) :
    population width (word % (1 <<< width)) = population width word := by
  unfold population
  apply Finset.sum_congr rfl
  intro i member
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.mp member]

private def octet (word : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256)))%16

private theorem octet_table : ∀ i : Fin 256, octet i.val = population 8 i.val := by decide +kernel

private theorem octet_exact (word : ℕ) : octet word = population 8 word := by
  have exact_table := octet_table ⟨word%256, Nat.mod_lt _ (by decide)⟩
  have lookup : octet (word%256) = octet word := by simp [octet]
  rw [lookup] at exact_table
  exact exact_table.trans (crop 8 word)

private def pop32 (word : ℕ) : ℕ :=
  octet word + (octet (word >>> 8) + (octet (word >>> 16) + octet (word >>> 24)))

private theorem pop32_exact (word : ℕ) : pop32 word = population 32 word := by
  rw [show (32 : ℕ) = 8+(8+(8+8)) by decide, divide 8 24, divide 8 16, divide 8 8]
  simp only [pop32, octet_exact, ← Nat.shiftRight_add]

private def width (n : ℕ) : ℕ := 32*2^n

private theorem double_width (n : ℕ) : width (n+1) = width n + width n := by
  simp [width, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

private theorem population_full (n : ℕ) : population n ((1 <<< n)-1) = n := by
  unfold population
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      simp [Finset.mem_range.mp hi]
    _ = _ := by simp

def countBlock : ℕ → ℕ → ℕ
  | 0, word => if word = 0 then 0 else
      if word = (1 <<< width 0)-1 then width 0 else pop32 word
  | step+1, word =>
    if word = 0 then 0 else if word = (1 <<< width (step+1))-1 then width (step+1) else
      let half := width step
      countBlock step (word % (1 <<< half)) + countBlock step (word >>> half)

theorem exactCount (depth word : ℕ) : countBlock depth word = population (width depth) word := by
  induction depth generalizing word with
  | zero =>
    by_cases empty : word = 0
    · subst word
      simp [countBlock, population]
    · by_cases full : word = (1 <<< width 0)-1
      · rw [countBlock, if_neg empty, if_pos full, full, population_full]
      · rw [countBlock, if_neg empty, if_neg full]
        exact pop32_exact word
  | succ depth ih =>
    by_cases empty : word = 0
    · subst word
      simp [countBlock, population]
    · by_cases full : word = (1 <<< width (depth+1))-1
      · rw [countBlock, if_neg empty, if_pos full, full, population_full]
      · rw [countBlock, if_neg empty, if_neg full]
        dsimp only
        rw [ih, ih, double_width, divide, crop]

theorem boundedCount (left right word : ℕ) (fit : word < 2^left) :
    population (left+right) word = population left word := by
  have zero : word >>> left = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt fit
  rw [divide, zero]
  simp [population]

theorem card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1:ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

def prefixPop (depth width word : ℕ) : ℕ :=
  countBlock depth (word % (1 <<< width))

theorem prefixPop_exact {depth width word : ℕ} (h : width ≤ 32*2^depth) :
    prefixPop depth width word = population width word := by
  unfold prefixPop
  rw [exactCount]
  have hw : PrimePopulation.width depth = width+(PrimePopulation.width depth-width) := by
    change width ≤ PrimePopulation.width depth at h
    omega
  conv_lhs => rw [hw,divide,crop]
  have hz : (word % (1 <<< width)) >>> width = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
  simp [hz,population]

def oddCount (width : ℕ) : ℕ :=
  Nat.count (fun i => (2*i+1).Prime) width

def checkedSegment (ps : List ℕ) (markDepth popDepth base width : ℕ) : ℕ :=
  width - prefixPop popDepth width (OMA.PrimeProgression.composite ps markDepth base width)

theorem checkedSegment_lower {ps : List ℕ} {bound markDepth popDepth base width : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (hw : width < 2^markDepth)
    (hpop : width ≤ 32*2^popDepth)
    (limit : 2*(base+width) ≤ (bound+1)^2) :
    checkedSegment ps markDepth popDepth base width ≤
      Nat.count (fun i => (2*(base+i)+1).Prime) width := by
  let word := OMA.PrimeProgression.composite ps markDepth base width
  unfold checkedSegment
  change width - prefixPop popDepth width word ≤ _
  rw [prefixPop_exact hpop,card_eq,Nat.count_eq_card_filter_range]
  have all := Finset.card_filter_add_card_filter_not (s:=Finset.range width) (fun i => word.testBit i = true)
  rw [Finset.card_range] at all
  have decomp : width-((Finset.range width).filter fun i => word.testBit i = true).card =
      ((Finset.range width).filter fun i => ¬word.testBit i = true).card := by omega
  rw [decomp]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hin,hzero⟩ := Finset.mem_filter.mp hi
  have hlt := Finset.mem_range.mp hin
  exact Finset.mem_filter.mpr ⟨hin,OMA.PrimeProgression.unmarked_prime complete hw hlt
    (by omega) (Bool.eq_false_iff.mpr hzero)⟩

theorem checkedSegment_add {ps : List ℕ} {bound markDepth popDepth base width current : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (hw : width<2^markDepth) (hpop : width≤32*2^popDepth)
    (limit : 2*(base+width)≤(bound+1)^2) (hc : current ≤ oddCount base) :
    current + checkedSegment ps markDepth popDepth base width ≤ oddCount (base+width) := by
  unfold oddCount at hc ⊢
  rw [Nat.count_add]
  exact Nat.add_le_add hc (checkedSegment_lower complete hw hpop limit)

theorem oddCount_le_primeCounting {n slots : ℕ} (lo : 2 ≤ n) (hi : slots ≤ (n+1)/2) :
    1+oddCount slots ≤ n.primeCounting := by
  let f : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by intro i j eq; change 2*i+1 = 2*j+1 at eq; omega⟩
  let odd := ((Finset.range slots).filter (fun i => (2*i+1).Prime)).map f
  have two : 2 ∉ odd := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
    change 2*i+1 = 2 at eq
    omega
  have incl : insert 2 odd ⊆ Nat.primesLE n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primesLE.mpr ⟨lo,Nat.prime_two⟩
    · obtain ⟨i,hi',eq⟩ := Finset.mem_map.mp hx
      obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hi'
      have hlt := Finset.mem_range.mp hr
      change 2*i+1 = x at eq
      exact Nat.mem_primesLE.mpr ⟨by omega,eq ▸ hp⟩
  have h := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem two,Nat.primesLE_card_eq_primeCounting] at h
  have hc : odd.card = oddCount slots := by
    unfold odd oddCount
    rw [Finset.card_map,Nat.count_eq_card_filter_range]
  omega

end OMA.PrimePopulation

namespace OMA.PrimePopulation

theorem oddCount_eq_primeCounting {n : ℕ} (hn : 2≤n) :
    n.primeCounting = 1+oddCount ((n+1)/2) := by
  apply le_antisymm ?_ (oddCount_le_primeCounting hn (slots := (n+1)/2) (le_refl _))
  let f : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by
    intro i j eq
    change 2*i+1=2*j+1 at eq
    omega⟩
  let odd := ((Finset.range ((n+1)/2)).filter (fun i => (2*i+1).Prime)).map f
  have two : 2 ∉ odd := by
    intro has
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp has
    change 2*i+1=2 at eq
    omega
  have covers : Nat.primesLE n ⊆ insert 2 odd := by
    intro p hp
    obtain ⟨hpn,prime⟩ := Nat.mem_primesLE.mp hp
    apply Finset.mem_insert.mpr
    rcases prime.eq_two_or_odd with e|r
    · exact Or.inl e
    · right
      have value : 2*(p/2)+1=p := by omega
      have hlt : p/2<(n+1)/2 := by omega
      exact Finset.mem_map.mpr ⟨p/2,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt,value.symm ▸ prime⟩,value⟩
  have h := Finset.card_le_card covers
  rw [Finset.card_insert_of_notMem two,Nat.primesLE_card_eq_primeCounting] at h
  have eq : odd.card=oddCount ((n+1)/2) := by
    unfold odd oddCount
    rw [Finset.card_map,Nat.count_eq_card_filter_range]
  omega

end OMA.PrimePopulation

/- The test uses each odd trial divisor up through the relevant square root. -/
namespace OMA.PrimeSieveBase

private def checks (trial q : ℕ) : Bool :=
  decide (3≤q ∧ q%2=1) &&
  (List.range' 3 (trial-2)).all (fun k => decide (q≤k ∨ q%k≠0))

def smallPrimes (bound trial : ℕ) : List ℕ :=
  (List.range (bound+1)).filter (checks trial)

theorem mem_smallPrimes {q bound trial : ℕ} (hq : q≤bound) (prime : q.Prime) (odd : q%2=1) :
    q ∈ smallPrimes bound trial := by
  unfold smallPrimes checks
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨by omega,⟨by have := prime.two_le; omega,odd⟩,?_⟩
  intro k member
  have lower := (List.mem_range'_1.mp member).1
  by_cases order : q≤k
  · exact Or.inl order
  · right
    intro zero
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero zero) (by omega) (by omega) prime

theorem prime_of_mem_smallPrimes {q bound trial : ℕ} (stop : bound<(trial+1)^2)
    (member : q ∈ smallPrimes bound trial) : q.Prime := by
  unfold smallPrimes checks at member
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at member
  obtain ⟨within,⟨large,odd⟩,filter⟩ := member
  by_contra hn
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dvd : p∣q := Nat.minFac_dvd q
  have podd : p%2=1 := hp.eq_two_or_odd.resolve_left (by
    intro h
    rw [h] at dvd
    have zero := Nat.mod_eq_zero_of_dvd dvd
    omega)
  have plarge : 3≤p := by have := hp.two_le; omega
  have psmall : p≤trial := by
    by_contra! ht
    have hpow : (trial+1)^2≤p^2 := Nat.pow_le_pow_left ht 2
    have hl := Nat.minFac_sq_le_self (by omega : 0<q) hn
    change p^2≤q at hl
    omega
  have lt : p<q := (Nat.not_prime_iff_minFac_lt (by omega : 2≤q)).mp hn
  have hb : p ∈ List.range' 3 (trial-2) := List.mem_range'_1.mpr ⟨plarge,by omega⟩
  exact (filter p hb).elim (fun h => (Nat.not_le_of_lt lt) h) (fun h => h (Nat.mod_eq_zero_of_dvd dvd))

end OMA.PrimeSieveBase

namespace OMA.PrimePopulation

abbrev Row := ℕ × ℕ × ℕ × ℕ

def popDepth (span : ℕ) : ℕ :=
  if span ≤ 32 then 0 else (span/32).log2+1

private theorem depth_bound (span : ℕ) : span ≤ 32*2^(popDepth span) := by
  unfold popDepth
  split
  · simpa
  · have h : span/32 < 2^((span/32).log2+1) := Nat.lt_log2_self
    omega

def sliceOdd (word left span : ℕ) : ℕ :=
  span - prefixPop (popDepth span) span (word >>> left)

theorem sliceOdd_lower {ps : List ℕ} {bound markDepth base width left span : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (hw : width<2^markDepth) (cap : 2*(base+width)≤(bound+1)^2)
    (inside : left+span ≤ width) :
    sliceOdd (OMA.PrimeProgression.composite ps markDepth base width) left span ≤
      Nat.count (fun i => (2*(base+(left+i))+1).Prime) span := by
  let word := OMA.PrimeProgression.composite ps markDepth base width
  unfold sliceOdd
  rw [prefixPop_exact (depth_bound span), card_eq, Nat.count_eq_card_filter_range]
  have all := Finset.card_filter_add_card_filter_not (s:=Finset.range span) (fun i => (word >>> left).testBit i = true)
  rw [Finset.card_range] at all
  have decomp : span-((Finset.range span).filter fun i => (word >>> left).testBit i = true).card =
      ((Finset.range span).filter fun i => ¬(word >>> left).testBit i = true).card := by omega
  rw [show OMA.PrimeProgression.composite ps markDepth base width = word from rfl, decomp]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hin,hzero⟩ := Finset.mem_filter.mp hi
  have hlt := Finset.mem_range.mp hin
  rw [Nat.testBit_shiftRight] at hzero
  exact Finset.mem_filter.mpr ⟨hin,OMA.PrimeProgression.unmarked_prime complete hw
    (by omega : left+i<width) (by omega) (Bool.eq_false_iff.mpr hzero)⟩

def checkRows (base width word : ℕ) : ℕ → ℕ → List Row → Bool
  | _, _, [] => true
  | left, count, row::rest =>
      let n := row.1
      let slots := (n+1)/2
      let span := slots-(base+left)
      let delta := sliceOdd word left span
      (decide (2≤n ∧ base+left ≤ slots ∧ slots ≤ base+width ∧ row.2.2.1 ≤ 1+count+delta)) &&
        checkRows base width word (slots-base) (row.2.2.1-1) rest

theorem checkRows_counts {ps : List ℕ} {bound markDepth base width : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (hw : width<2^markDepth) (cap : 2*(base+width)≤(bound+1)^2) (rows : List Row)
    {left count : ℕ} (start : count ≤ oddCount (base+left))
    (check : checkRows base width (OMA.PrimeProgression.composite ps markDepth base width)
      left count rows = true) :
    ∀ row ∈ rows, 2≤row.1 ∧ row.2.2.1 ≤ 1+oddCount ((row.1+1)/2) := by
  induction rows generalizing left count with
  | nil => simp
  | cons r rows ih =>
    let word := OMA.PrimeProgression.composite ps markDepth base width
    let slots := (r.1+1)/2
    let span := slots-(base+left)
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨hn, hleft, hend, hcount⟩,hrest⟩ := check
    change base+left ≤ slots at hleft
    change slots ≤ base+width at hend
    have inside : left+span ≤ width := by dsimp [span]; omega
    have hdelta := sliceOdd_lower complete hw cap inside
    have slotsEq : (base+left)+span = slots := by dsimp [span]; omega
    have hc : count+sliceOdd word left span ≤ oddCount slots := by
      rw [← slotsEq, oddCount, Nat.count_add]
      exact Nat.add_le_add start (by simpa only [Nat.add_assoc] using hdelta)
    change r.2.2.1 ≤ 1+count+sliceOdd word left span at hcount
    have hl : r.2.2.1 ≤ 1+oddCount slots := by omega
    have next : r.2.2.1-1 ≤ oddCount (base+(slots-base)) := by
      have heq : base+(slots-base)=slots := by omega
      rw [heq]
      omega
    intro row hrow
    rcases List.mem_cons.mp hrow with rfl|hm
    · exact ⟨hn,hl⟩
    · exact ih next hrest row hm

theorem checkRows_sound {ps : List ℕ} {bound markDepth base width : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (hw : width<2^markDepth) (cap : 2*(base+width)≤(bound+1)^2) (rows : List Row)
    {left count : ℕ} (start : count ≤ oddCount (base+left))
    (check : checkRows base width (OMA.PrimeProgression.composite ps markDepth base width)
      left count rows = true) :
    ∀ row ∈ rows, row.2.2.1 ≤ row.1.primeCounting := by
  intro row hr
  have h := checkRows_counts complete hw cap rows start check row hr
  exact h.2.trans (oddCount_le_primeCounting h.1 (le_refl _))

end OMA.PrimePopulation

open OMA.PrimePopulation OMA.PrimeProgression

private def basePrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347]

private def rosterEquality : PLift (OMA.PrimeSieveBase.smallPrimes 5349 73 = basePrimes) :=
  ⟨by decide +kernel⟩

private theorem baseComplete : ∀ p ≤ 5349, p.Prime → p%2=1 → p∈basePrimes := by
  intro p hp prime odd
  rw [← rosterEquality.down]
  exact OMA.PrimeSieveBase.mem_smallPrimes hp prime odd

private theorem bounds_from_counts {rows : List Row}
    (h : ∀ row ∈ rows, 2 ≤ row.1 ∧ row.2.2.1 ≤ 1+oddCount ((row.1+1)/2)) :
    ∀ row ∈ rows, row.2.2.1 ≤ row.1.primeCounting := by
  intro row hr
  have hrow := h row hr
  exact hrow.2.trans (oddCount_le_primeCounting hrow.1 (le_refl _))

private theorem dispatchMiddle
    (check35 : ∀ row ∈ (Classical.choose chunk035_data), row.2.2.1 ≤ row.1.primeCounting)
    (check36 : ∀ row ∈ (Classical.choose chunk036_data), row.2.2.1 ≤ row.1.primeCounting)
    (check37 : ∀ row ∈ (Classical.choose chunk037_data), row.2.2.1 ≤ row.1.primeCounting)
    (check38 : ∀ row ∈ (Classical.choose chunk038_data), row.2.2.1 ≤ row.1.primeCounting)
    (check39 : ∀ row ∈ (Classical.choose chunk039_data), row.2.2.1 ≤ row.1.primeCounting)
    (check40 : ∀ row ∈ (Classical.choose chunk040_data), row.2.2.1 ≤ row.1.primeCounting)
    (check41 : ∀ row ∈ (Classical.choose chunk041_data), row.2.2.1 ≤ row.1.primeCounting)
    (check42 : ∀ row ∈ (Classical.choose chunk042_data), row.2.2.1 ≤ row.1.primeCounting)
    (check43 : ∀ row ∈ (Classical.choose chunk043_data), row.2.2.1 ≤ row.1.primeCounting)
    (check44 : ∀ row ∈ (Classical.choose chunk044_data), row.2.2.1 ≤ row.1.primeCounting)
    (check45 : ∀ row ∈ (Classical.choose chunk045_data), row.2.2.1 ≤ row.1.primeCounting)
    (check46 : ∀ row ∈ (Classical.choose chunk046_data), row.2.2.1 ≤ row.1.primeCounting)
    (check47 : ∀ row ∈ (Classical.choose chunk047_data), row.2.2.1 ≤ row.1.primeCounting)
    (check48 : ∀ row ∈ (Classical.choose chunk048_data), row.2.2.1 ≤ row.1.primeCounting)
    (check49 : ∀ row ∈ (Classical.choose chunk049_data), row.2.2.1 ≤ row.1.primeCounting)
    (check50 : ∀ row ∈ (Classical.choose chunk050_data), row.2.2.1 ≤ row.1.primeCounting)
    (check51 : ∀ row ∈ (Classical.choose chunk051_data), row.2.2.1 ≤ row.1.primeCounting)
    (check52 : ∀ row ∈ (Classical.choose chunk052_data), row.2.2.1 ≤ row.1.primeCounting)
    (check53 : ∀ row ∈ (Classical.choose chunk053_data), row.2.2.1 ≤ row.1.primeCounting)
    (check54 : ∀ row ∈ (Classical.choose chunk054_data), row.2.2.1 ≤ row.1.primeCounting)
    (check55 : ∀ row ∈ (Classical.choose chunk055_data), row.2.2.1 ≤ row.1.primeCounting)
    (check56 : ∀ row ∈ (Classical.choose chunk056_data), row.2.2.1 ≤ row.1.primeCounting)
    (check57 : ∀ row ∈ (Classical.choose chunk057_data), row.2.2.1 ≤ row.1.primeCounting)
    (check58 : ∀ row ∈ (Classical.choose chunk058_data), row.2.2.1 ≤ row.1.primeCounting)
    (check59 : ∀ row ∈ (Classical.choose chunk059_data), row.2.2.1 ≤ row.1.primeCounting)
    (check60 : ∀ row ∈ (Classical.choose chunk060_data), row.2.2.1 ≤ row.1.primeCounting)
    (check61 : ∀ row ∈ (Classical.choose chunk061_data), row.2.2.1 ≤ row.1.primeCounting)
    (check62 : ∀ row ∈ (Classical.choose chunk062_data), row.2.2.1 ≤ row.1.primeCounting)
    (check63 : ∀ row ∈ (Classical.choose chunk063_data), row.2.2.1 ≤ row.1.primeCounting)
    (check64 : ∀ row ∈ (Classical.choose chunk064_data), row.2.2.1 ≤ row.1.primeCounting)
    (check65 : ∀ row ∈ (Classical.choose chunk065_data), row.2.2.1 ≤ row.1.primeCounting)
    (check66 : ∀ row ∈ (Classical.choose chunk066_data), row.2.2.1 ≤ row.1.primeCounting)
    (check67 : ∀ row ∈ (Classical.choose chunk067_data), row.2.2.1 ≤ row.1.primeCounting)
    (check68 : ∀ row ∈ (Classical.choose chunk068_data), row.2.2.1 ≤ row.1.primeCounting)
    (check69 : ∀ row ∈ (Classical.choose chunk069_data), row.2.2.1 ≤ row.1.primeCounting) : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H2_R1.H2
  rw [Classical.choose_spec middleRows_data]
  exact List.forall_mem_append.mpr ⟨check35,List.forall_mem_append.mpr ⟨check36,List.forall_mem_append.mpr ⟨check37,List.forall_mem_append.mpr ⟨check38,List.forall_mem_append.mpr ⟨check39,List.forall_mem_append.mpr ⟨check40,List.forall_mem_append.mpr ⟨check41,List.forall_mem_append.mpr ⟨check42,List.forall_mem_append.mpr ⟨check43,List.forall_mem_append.mpr ⟨check44,List.forall_mem_append.mpr ⟨check45,List.forall_mem_append.mpr ⟨check46,List.forall_mem_append.mpr ⟨check47,List.forall_mem_append.mpr ⟨check48,List.forall_mem_append.mpr ⟨check49,List.forall_mem_append.mpr ⟨check50,List.forall_mem_append.mpr ⟨check51,List.forall_mem_append.mpr ⟨check52,List.forall_mem_append.mpr ⟨check53,List.forall_mem_append.mpr ⟨check54,List.forall_mem_append.mpr ⟨check55,List.forall_mem_append.mpr ⟨check56,List.forall_mem_append.mpr ⟨check57,List.forall_mem_append.mpr ⟨check58,List.forall_mem_append.mpr ⟨check59,List.forall_mem_append.mpr ⟨check60,List.forall_mem_append.mpr ⟨check61,List.forall_mem_append.mpr ⟨check62,List.forall_mem_append.mpr ⟨check63,List.forall_mem_append.mpr ⟨check64,List.forall_mem_append.mpr ⟨check65,List.forall_mem_append.mpr ⟨check66,List.forall_mem_append.mpr ⟨check67,List.forall_mem_append.mpr ⟨check68,check69⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem segStep {b w c d : ℕ} (hs : c ≤ oddCount b) (hw : w < 2 ^ 20) (hp : w ≤ 32 * 2 ^ 13)
    (cap : 2 * (b + w) ≤ (5349 + 1) ^ 2) (g : checkedSegment basePrimes 20 13 b w = d) : c + d ≤ oddCount (b + w) := by
  have h := checkedSegment_add baseComplete (markDepth := 20) (popDepth := 13) (base := b) (width := w) (current := c) hw hp cap hs
  rwa [g] at h

private theorem chunkStep {rows : List Row} {b w c x y c' z : ℕ} (hs : c ≤ oddCount b) (hw : w < 2 ^ 20)
    (cap : 2 * (b + w) ≤ (5349 + 1) ^ 2) (g : checkRows b w (composite basePrimes 20 b w) 0 c rows = true)
    (last : (x, y, c' + 1, z) ∈ rows) :
    (∀ row ∈ rows, row.2.2.1 ≤ row.1.primeCounting) ∧ c' ≤ oddCount ((x + 1) / 2) := by
  have counts := checkRows_counts baseComplete (markDepth := 20) (base := b) (width := w) hw cap rows (left := 0) (count := c) hs g
  exact ⟨fun row hr => (counts row hr).2.trans (oddCount_le_primeCounting (counts row hr).1 le_rfl),
    by have := (counts _ last).2; dsimp only at this; omega⟩


private def s0 := segStep (b := 0) (w := 262144) (c := 0) (d := 43389) (Nat.zero_le _) (by decide) (by decide) (by decide)
  (by decide +kernel)

private def s1 := segStep (w := 262144) (d := 38635) s0 (by decide) (by decide) (by decide) (by decide +kernel)

private def s2 := segStep (w := 262144) (d := 37243) s1 (by decide) (by decide) (by decide) (by decide +kernel)

private def s3 := segStep (w := 262144) (d := 36343) s2 (by decide) (by decide) (by decide) (by decide +kernel)

private def s4 := segStep (w := 262144) (d := 35697) s3 (by decide) (by decide) (by decide) (by decide +kernel)

private def s5 := segStep (w := 262144) (d := 35241) s4 (by decide) (by decide) (by decide) (by decide +kernel)

private def s6 := segStep (w := 262144) (d := 34829) s5 (by decide) (by decide) (by decide) (by decide +kernel)

private def s7 := segStep (w := 262144) (d := 34569) s6 (by decide) (by decide) (by decide) (by decide +kernel)

private def s8 := segStep (w := 262144) (d := 34230) s7 (by decide) (by decide) (by decide) (by decide +kernel)

private def s9 := segStep (w := 262144) (d := 34018) s8 (by decide) (by decide) (by decide) (by decide +kernel)

private def s10 := segStep (w := 262144) (d := 33711) s9 (by decide) (by decide) (by decide) (by decide +kernel)

private def s11 := segStep (w := 262144) (d := 33596) s10 (by decide) (by decide) (by decide) (by decide +kernel)

private def s12 := segStep (w := 262144) (d := 33379) s11 (by decide) (by decide) (by decide) (by decide +kernel)

private def s13 := segStep (w := 245995) (d := 31270) s12 (by decide) (by decide) (by decide) (by decide +kernel)

private def k0 := chunkStep (rows := Classical.choose chunk035_data) (w := 159053) (x := 7625840) (y := 7630540) (c' := 516211) (z := 5852) s13
  (by decide) (by decide) (by rw [Classical.choose_spec chunk035_data]; decide +kernel) (by rw [Classical.choose_spec chunk035_data]; decide)

private def k1 := chunkStep (rows := Classical.choose chunk036_data) (w := 164757) (x := 7955354) (y := 7960809) (c' := 536974) (z := 5868) k0.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk036_data]; decide +kernel) (by rw [Classical.choose_spec chunk036_data]; decide)

private def k2 := chunkStep (rows := Classical.choose chunk037_data) (w := 160428) (x := 8276209) (y := 8282017) (c' := 557108) (z := 5883) k1.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk037_data]; decide +kernel) (by rw [Classical.choose_spec chunk037_data]; decide)

private def k3 := chunkStep (rows := Classical.choose chunk038_data) (w := 164044) (x := 8604298) (y := 8610288) (c' := 577711) (z := 5897) k2.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk038_data]; decide +kernel) (by rw [Classical.choose_spec chunk038_data]; decide)

private def k4 := chunkStep (rows := Classical.choose chunk039_data) (w := 197426) (x := 8999150) (y := 9004918) (c' := 602431) (z := 5913) k3.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk039_data]; decide +kernel) (by rw [Classical.choose_spec chunk039_data]; decide)

private def k5 := chunkStep (rows := Classical.choose chunk040_data) (w := 188777) (x := 9376703) (y := 9383919) (c' := 625965) (z := 5929) k4.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk040_data]; decide +kernel) (by rw [Classical.choose_spec chunk040_data]; decide)

private def k6 := chunkStep (rows := Classical.choose chunk041_data) (w := 200224) (x := 9777151) (y := 9783208) (c' := 650830) (z := 5944) k5.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk041_data]; decide +kernel) (by rw [Classical.choose_spec chunk041_data]; decide)

private def k7 := chunkStep (rows := Classical.choose chunk042_data) (w := 182511) (x := 10142174) (y := 10148599) (c' := 673433) (z := 5958) k6.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk042_data]; decide +kernel) (by rw [Classical.choose_spec chunk042_data]; decide)

private def k8 := chunkStep (rows := Classical.choose chunk043_data) (w := 173784) (x := 10489742) (y := 10495812) (c' := 694969) (z := 5970) k7.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk043_data]; decide +kernel) (by rw [Classical.choose_spec chunk043_data]; decide)

private def k9 := chunkStep (rows := Classical.choose chunk044_data) (w := 209300) (x := 10908342) (y := 10916145) (c' := 720855) (z := 5985) k8.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk044_data]; decide +kernel) (by rw [Classical.choose_spec chunk044_data]; decide)

private def k10 := chunkStep (rows := Classical.choose chunk045_data) (w := 230505) (x := 11369352) (y := 11376715) (c' := 749252) (z := 6000) k9.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk045_data]; decide +kernel) (by rw [Classical.choose_spec chunk045_data]; decide)

private def k11 := chunkStep (rows := Classical.choose chunk046_data) (w := 236518) (x := 11842388) (y := 11850288) (c' := 778351) (z := 6015) k10.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk046_data]; decide +kernel) (by rw [Classical.choose_spec chunk046_data]; decide)

private def k12 := chunkStep (rows := Classical.choose chunk047_data) (w := 257761) (x := 12357910) (y := 12367194) (c' := 809989) (z := 6031) k11.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk047_data]; decide +kernel) (by rw [Classical.choose_spec chunk047_data]; decide)

private def k13 := chunkStep (rows := Classical.choose chunk048_data) (w := 288518) (x := 12934946) (y := 12943060) (c' := 845298) (z := 6047) k12.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk048_data]; decide +kernel) (by rw [Classical.choose_spec chunk048_data]; decide)

private def k14 := chunkStep (rows := Classical.choose chunk049_data) (w := 262568) (x := 13460082) (y := 13467635) (c' := 877222) (z := 6062) k13.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk049_data]; decide +kernel) (by rw [Classical.choose_spec chunk049_data]; decide)

private def k15 := chunkStep (rows := Classical.choose chunk050_data) (w := 259512) (x := 13979106) (y := 13987308) (c' := 908819) (z := 6076) k14.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk050_data]; decide +kernel) (by rw [Classical.choose_spec chunk050_data]; decide)

private def k16 := chunkStep (rows := Classical.choose chunk051_data) (w := 275562) (x := 14530230) (y := 14538267) (c' := 942288) (z := 6090) k15.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk051_data]; decide +kernel) (by rw [Classical.choose_spec chunk051_data]; decide)

private def k17 := chunkStep (rows := Classical.choose chunk052_data) (w := 289485) (x := 15109199) (y := 15118340) (c' := 977303) (z := 6105) k16.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk052_data]; decide +kernel) (by rw [Classical.choose_spec chunk052_data]; decide)

private def k18 := chunkStep (rows := Classical.choose chunk053_data) (w := 269840) (x := 15648880) (y := 15658554) (c' := 1009918) (z := 6118) k17.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk053_data]; decide +kernel) (by rw [Classical.choose_spec chunk053_data]; decide)

private def k19 := chunkStep (rows := Classical.choose chunk054_data) (w := 295343) (x := 16239565) (y := 16247785) (c' := 1045539) (z := 6131) k18.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk054_data]; decide +kernel) (by rw [Classical.choose_spec chunk054_data]; decide)

private def k20 := chunkStep (rows := Classical.choose chunk055_data) (w := 291783) (x := 16823132) (y := 16834680) (c' := 1080660) (z := 6145) k19.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk055_data]; decide +kernel) (by rw [Classical.choose_spec chunk055_data]; decide)

private def k21 := chunkStep (rows := Classical.choose chunk056_data) (w := 335914) (x := 17494959) (y := 17506889) (c' := 1121073) (z := 6159) k20.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk056_data]; decide +kernel) (by rw [Classical.choose_spec chunk056_data]; decide)

private def k22 := chunkStep (rows := Classical.choose chunk057_data) (w := 374291) (x := 18243541) (y := 18253998) (c' := 1165872) (z := 6174) k21.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk057_data]; decide +kernel) (by rw [Classical.choose_spec chunk057_data]; decide)

private def k23 := chunkStep (rows := Classical.choose chunk058_data) (w := 379597) (x := 19002735) (y := 19016402) (c' := 1211203) (z := 6190) k22.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk058_data]; decide +kernel) (by rw [Classical.choose_spec chunk058_data]; decide)

private def k24 := chunkStep (rows := Classical.choose chunk059_data) (w := 375472) (x := 19753680) (y := 19765907) (c' := 1255898) (z := 6204) k23.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk059_data]; decide +kernel) (by rw [Classical.choose_spec chunk059_data]; decide)

private def k25 := chunkStep (rows := Classical.choose chunk060_data) (w := 393800) (x := 20541280) (y := 20552117) (c' := 1302704) (z := 6218) k24.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk060_data]; decide +kernel) (by rw [Classical.choose_spec chunk060_data]; decide)

private def k26 := chunkStep (rows := Classical.choose chunk061_data) (w := 393267) (x := 21327813) (y := 21339799) (c' := 1349378) (z := 6232) k25.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk061_data]; decide +kernel) (by rw [Classical.choose_spec chunk061_data]; decide)

private def k27 := chunkStep (rows := Classical.choose chunk062_data) (w := 422741) (x := 22173296) (y := 22185041) (c' := 1399459) (z := 6246) k26.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk062_data]; decide +kernel) (by rw [Classical.choose_spec chunk062_data]; decide)

private def k28 := chunkStep (rows := Classical.choose chunk063_data) (w := 402564) (x := 22978424) (y := 22992841) (c' := 1446944) (z := 6260) k27.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk063_data]; decide +kernel) (by rw [Classical.choose_spec chunk063_data]; decide)

private def k29 := chunkStep (rows := Classical.choose chunk064_data) (w := 436270) (x := 23850964) (y := 23862016) (c' := 1498311) (z := 6273) k28.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk064_data]; decide +kernel) (by rw [Classical.choose_spec chunk064_data]; decide)

private def k30 := chunkStep (rows := Classical.choose chunk065_data) (w := 454570) (x := 24760103) (y := 24774326) (c' := 1551889) (z := 6287) k29.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk065_data]; decide +kernel) (by rw [Classical.choose_spec chunk065_data]; decide)

private def k31 := chunkStep (rows := Classical.choose chunk066_data) (w := 453475) (x := 25667054) (y := 25682550) (c' := 1604957) (z := 6301) k30.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk066_data]; decide +kernel) (by rw [Classical.choose_spec chunk066_data]; decide)

private def k32 := chunkStep (rows := Classical.choose chunk067_data) (w := 458243) (x := 26583540) (y := 26596880) (c' := 1658716) (z := 6313) k31.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk067_data]; decide +kernel) (by rw [Classical.choose_spec chunk067_data]; decide)

private def k33 := chunkStep (rows := Classical.choose chunk068_data) (w := 491465) (x := 27566469) (y := 27582669) (c' := 1716124) (z := 6327) k32.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk068_data]; decide +kernel) (by rw [Classical.choose_spec chunk068_data]; decide)

private def k34 := chunkStep (rows := Classical.choose chunk069_data) (w := 527127) (x := 28620723) (y := 28638959) (c' := 1777637) (z := 6341) k33.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk069_data]; decide +kernel) (by rw [Classical.choose_spec chunk069_data]; decide)

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H2_R1.H2 :=
  dispatchMiddle k0.1 k1.1 k2.1 k3.1 k4.1 k5.1 k6.1 k7.1 k8.1 k9.1 k10.1 k11.1 k12.1 k13.1 k14.1 k15.1 k16.1 k17.1 k18.1 k19.1 k20.1 k21.1 k22.1 k23.1 k24.1 k25.1 k26.1 k27.1 k28.1 k29.1 k30.1 k31.1 k32.1 k33.1 k34.1
