import OMAReductions.R_OeisA238281_conjecture_3_R1
import Mathlib

/- A bitmap for a bounded arithmetic progression. -/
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

set_option maxRecDepth 30000 in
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

end OMA.PrimePopulation

namespace OMA.PrimeProgression

private theorem prime_of_no_mark {ps : List ℕ} {depth base width i : ℕ}
    (roster : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (hw : width<2^depth)
    (prime : (2*(base+i)+1).Prime) : (composite ps depth base width).testBit i = false := by
  induction ps with
  | nil =>
    by_cases hb : base=0
    · subst base
      have hi : i≠0 := by intro hz; subst i; exact Nat.not_prime_one prime
      change (1 : ℕ).testBit i = false
      exact Bool.eq_false_iff.mpr fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
    · simp [composite, hb]
  | cons p ps ih =>
    obtain ⟨hp, odd⟩ := roster p (by simp)
    have tail : (composite ps depth base width).testBit i = false :=
      ih (fun q hq => roster q (List.mem_cons_of_mem _ hq))
    change (primeMarks p depth base width ||| composite ps depth base width).testBit i = false
    rw [Nat.testBit_or, tail, Bool.or_false]
    by_contra hm
    have flagged : Bit (primeMarks p depth base width) i := by
      cases h : (primeMarks p depth base width).testBit i <;> simp_all [Bit]
    let s := p*p/2
    let k := (base-s+(p-1))/p
    let offset := firstOffset p base
    have hoff : offset = s+p*k-base := rfl
    have hbase : base ≤ s+p*k := by
      have hmod := Nat.mod_lt (base-s+(p-1)) hp.pos
      have hdiv := Nat.div_add_mod (base-s+(p-1)) p
      change p*k+(base-s+(p-1))%p=base-s+(p-1) at hdiv
      omega
    change Bit (if offset < width then repeatMarks p depth (1+(width-1-offset)/p) <<< offset else 0) i at flagged
    split at flagged
    · rename_i hinside
      rw [shift_bit] at flagged
      have hdepth : 1+(width-1-offset)/p < 2^depth := by
        have hd := Nat.div_le_self (width-1-offset) p
        omega
      obtain ⟨j, _, hj⟩ := (repeatMarks_bit _ _ _ _ hdepth).mp flagged.2
      have hrow : base+i=s+p*(k+j) := by rw [Nat.mul_add]; omega
      have parity : (p*p)%2=1 := by rw [Nat.mul_mod, odd]
      have hs : 2*s+1=p*p := by dsimp [s]; omega
      have factor : 2*(base+i)+1=p*(p+2*(k+j)) := by
        rw [hrow]
        calc
          2 * (s + p * (k + j)) + 1 = (2*s+1)+2*(p*(k+j)) := by ring
          _ = _ := by rw [hs]; ring
      have lt : p < 2*(base+i)+1 := by
        rw [factor]
        calc
          p < p*2 := by have := hp.pos; omega
          _ ≤ p*(p+2*(k+j)) := Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
      exact (Nat.not_prime_of_dvd_of_lt ⟨_, factor⟩ hp.two_le lt) prime
    · simp [Bit] at flagged

theorem unmarked_iff_prime {ps : List ℕ} {bound depth base width i : ℕ}
    (roster : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hw : width<2^depth) (hi : i<width) (cap : 2*(base+width)≤(bound+1)^2) :
    (composite ps depth base width).testBit i = false ↔ (2*(base+i)+1).Prime :=
  ⟨unmarked_prime complete hw hi (by omega), prime_of_no_mark roster hw⟩

end OMA.PrimeProgression

namespace OMA.PrimePopulation

theorem sliceOdd_exact {ps : List ℕ} {bound markDepth base width left span : ℕ}
    (roster : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hw : width<2^markDepth) (cap : 2*(base+width)≤(bound+1)^2)
    (inside : left+span ≤ width) :
    sliceOdd (OMA.PrimeProgression.composite ps markDepth base width) left span =
      Nat.count (fun i => (2*(base+left+i)+1).Prime) span := by
  let word := OMA.PrimeProgression.composite ps markDepth base width
  unfold sliceOdd
  change span-prefixPop (popDepth span) span (word >>> left) = _
  rw [prefixPop_exact (depth_bound span), card_eq, Nat.count_eq_card_filter_range]
  have all := Finset.card_filter_add_card_filter_not (s:=Finset.range span)
    (fun i => (word >>> left).testBit i = true)
  rw [Finset.card_range] at all
  have decomp : span-((Finset.range span).filter fun i => (word >>> left).testBit i = true).card =
      ((Finset.range span).filter fun i => ¬(word >>> left).testBit i = true).card := by omega
  rw [decomp]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true, Nat.testBit_shiftRight]
  constructor
  · intro ⟨hi, hm⟩
    exact ⟨hi, by simpa only [Nat.add_assoc] using
      (OMA.PrimeProgression.unmarked_iff_prime roster complete hw (by omega) cap).mp hm⟩
  · intro ⟨hi, hp⟩
    exact ⟨hi, (OMA.PrimeProgression.unmarked_iff_prime roster complete hw (by omega) cap).mpr
      (by simpa only [Nat.add_assoc] using hp)⟩

theorem from_two_endpoints {a b : ℕ} (ha : 2≤a) (hab : a≤b) :
    b.primeCounting-a.primeCounting =
      Nat.count (fun i => (2*((a+1)/2+i)+1).Prime) ((b+1)/2-(a+1)/2) := by
  let x := (a+1)/2
  let y := (b+1)/2
  rw [oddCount_eq_primeCounting ha, oddCount_eq_primeCounting (ha.trans hab)]
  let f : ℕ → Prop := fun i => (2*i+1).Prime
  change 1+Nat.count f y-(1+Nat.count f x) = Nat.count (fun i => f (x+i)) (y-x)
  have hsplit : Nat.count f y = Nat.count f x+Nat.count (fun i => f (x+i)) (y-x) := by
    conv_lhs => rw [show y=x+(y-x) by dsimp [x,y]; omega]
    exact Nat.count_add f x (y-x)
  omega

theorem index_bound {n k : ℕ} (hn : 0<n) (h : k.primeCounting<n) : k<Nat.nth Nat.Prime (n-1) := by
  by_contra! hk
  have hp := Nat.prime_nth_prime (n-1)
  have count : (Nat.nth Nat.Prime (n-1)).primeCounting = n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    unfold Nat.primeCounting'
    rw [Nat.count_succ]
    simp only [hp, if_true]
    rw [show Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)) = n-1 from Nat.primeCounting'_nth_eq _]
    omega
  have := Nat.monotone_primeCounting hk
  omega

end OMA.PrimePopulation

namespace OMA.PrimeIntervalTriple

open OMA.PrimePopulation

abbrev Witness := ℕ × ℕ × ℕ

def Witness.correct (r : Witness) : Prop :=
  let (n,k,_) := r
  0<k ∧ k<Nat.nth Nat.Prime (n-1) ∧
    ((k+1)*n).primeCounting-(k*n).primeCounting =
      ((k+2)*n).primeCounting-((k+1)*n).primeCounting ∧
    ((k+2)*n).primeCounting-((k+1)*n).primeCounting =
      ((k+3)*n).primeCounting-((k+2)*n).primeCounting

private def slots (x : ℕ) : ℕ := (x+1)/2

def check (base width word rankWord : ℕ) (r : Witness) : Bool :=
  let (n,k,c) := r
  let a := slots (k*n)
  let b := slots ((k+1)*n)
  let d := slots ((k+2)*n)
  let e := slots ((k+3)*n)
  decide (4<n ∧ 0<k ∧ base≤a ∧ e≤base+width) &&
    (decide (k<n+1) || decide (2≤k ∧ k≤3770 ∧ 1+sliceOdd rankWord 0 (slots k)<n)) &&
    decide (sliceOdd word (a-base) (b-a) = c ∧
      sliceOdd word (b-base) (d-b) = c ∧ sliceOdd word (d-base) (e-d) = c)

private theorem slice_difference {ps : List ℕ} {bound depth base width a b : ℕ}
    (primes : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hw : width<2^depth) (cap : 2*(base+width)≤(bound+1)^2)
    (lo : 2≤a) (ord : a≤b) (ha : base ≤ slots a) (hb : slots b≤base+width) :
    sliceOdd (OMA.PrimeProgression.composite ps depth base width) (slots a-base) (slots b-slots a) =
      b.primeCounting-a.primeCounting := by
  have hslots : slots a ≤ slots b := by unfold slots; omega
  have inside : slots a-base+(slots b-slots a) ≤ width := by omega
  rw [sliceOdd_exact primes complete hw cap inside, from_two_endpoints lo ord]
  rw [show base+(slots a-base)=slots a by omega]
  rfl

theorem sound {ps rankPrimes : List ℕ} {bound depth base width : ℕ}
    (primes : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (rankGood : ∀ p ∈ rankPrimes, p.Prime ∧ p%2=1)
    (rankComplete : ∀ p ≤ 61, p.Prime → p%2=1 → p ∈ rankPrimes)
    (hw : width<2^depth) (cap : 2*(base+width)≤(bound+1)^2) {r : Witness}
    (h : check base width (OMA.PrimeProgression.composite ps depth base width)
      (OMA.PrimeProgression.composite rankPrimes 11 0 1885) r = true) : r.correct := by
  obtain ⟨n,k,c⟩ := r
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn,hk,ha,he⟩, hidx⟩, s₀,s₁,s₂⟩ := h
  have index : k<Nat.nth Nat.Prime (n-1) := by
    rcases hidx with fast|slow
    · have := Nat.add_two_le_nth_prime (n-1)
      omega
    · obtain ⟨hlo,hhi,hpop⟩ := slow
      have hinside : 0+slots k ≤ 1885 := by unfold slots; omega
      have hcount := sliceOdd_exact rankGood rankComplete (by decide : 1885<2^11)
        (by decide : 2*(0+1885)≤(61+1)^2) hinside
      rw [hcount] at hpop
      apply index_bound (by omega)
      rw [oddCount_eq_primeCounting hlo]
      simpa only [Nat.zero_add,slots,oddCount] using hpop
  have hstart : 2≤k*n := by
    calc
      2 ≤ n := by omega
      _ ≤ k*n := by simpa using Nat.mul_le_mul_right n (show 1≤k by omega)
  have o₀ : k*n≤(k+1)*n := Nat.mul_le_mul_right n (by omega)
  have o₁ : (k+1)*n≤(k+2)*n := Nat.mul_le_mul_right n (by omega)
  have o₂ : (k+2)*n≤(k+3)*n := Nat.mul_le_mul_right n (by omega)
  have hmono {x y : ℕ} (hxy : x≤y) : slots x ≤ slots y := by unfold slots; omega
  have h₀ := slice_difference primes complete hw cap hstart o₀ ha
    (((hmono o₁).trans (hmono o₂)).trans he)
  have h₁ := slice_difference primes complete hw cap (hstart.trans o₀) o₁
    (ha.trans (hmono o₀)) ((hmono o₂).trans he)
  have h₂ := slice_difference primes complete hw cap ((hstart.trans o₀).trans o₁) o₂
    ((ha.trans (hmono o₀)).trans (hmono o₁)) he
  exact ⟨hk,index,(h₀.symm.trans s₀).trans (h₁.symm.trans s₁).symm,
    (h₁.symm.trans s₁).trans (h₂.symm.trans s₂).symm⟩

def rowBits (rows : List Witness) : ℕ :=
  rows.foldr (fun row bits => (1 <<< row.1) ||| bits) 0

theorem rowBits_member {rows : List Witness} {n : ℕ} :
    (rowBits rows).testBit n = true ↔ ∃ row ∈ rows, row.1=n := by
  induction rows with
  | nil => simp [rowBits]
  | cons r rs ih =>
    change OMA.PrimeProgression.Bit ((1 <<< r.1) ||| rowBits rs) n ↔ _
    rw [OMA.PrimeProgression.or_bit, OMA.PrimeProgression.one_mark]
    change (n=r.1 ∨ (rowBits rs).testBit n = true) ↔ _
    rw [ih]
    constructor
    · rintro (eq|⟨row,hrow,eq⟩)
      · exact ⟨r,by simp,eq.symm⟩
      · exact ⟨row,List.mem_cons_of_mem _ hrow,eq⟩
    · rintro ⟨row,hrow,eq⟩
      rcases List.mem_cons.mp hrow with rfl|hm
      · exact Or.inl eq.symm
      · exact Or.inr ⟨row,hm,eq⟩

theorem append_correct {xs ys : List Witness} (hx : ∀ row ∈ xs, Witness.correct row)
    (hy : ∀ row ∈ ys, Witness.correct row) : ∀ row ∈ xs++ys, Witness.correct row := by
  intro row hm
  rcases List.mem_append.mp hm with h|h
  · exact hx row h
  · exact hy row h

end OMA.PrimeIntervalTriple

namespace OMA.PrimeIntervalTriple

private def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem primes_exact : primes = OMA.PrimeSieveBase.smallPrimes 2595 50 := by decide +kernel

private theorem primes_prime : ∀ p ∈ primes, p.Prime ∧ p%2=1 := by
  intro p hp
  rw [primes_exact] at hp
  exact ⟨OMA.PrimeSieveBase.prime_of_mem_smallPrimes (by decide) hp,
    by unfold OMA.PrimeSieveBase.smallPrimes OMA.PrimeSieveBase.checks at hp
       simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hp
       exact hp.2.1.2⟩

private theorem primes_complete : ∀ p ≤ 2595, p.Prime → p%2=1 → p ∈ primes := by
  rw [primes_exact]
  intro p hp hprime hodd
  exact OMA.PrimeSieveBase.mem_smallPrimes hp hprime hodd

private def rankPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rankPrimes_exact : rankPrimes = OMA.PrimeSieveBase.smallPrimes 61 7 := by decide +kernel

private theorem rankPrimes_prime : ∀ p ∈ rankPrimes, p.Prime ∧ p%2=1 := by
  intro p hp
  rw [rankPrimes_exact] at hp
  exact ⟨OMA.PrimeSieveBase.prime_of_mem_smallPrimes (by decide) hp,
    by unfold OMA.PrimeSieveBase.smallPrimes OMA.PrimeSieveBase.checks at hp
       simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hp
       exact hp.2.1.2⟩

private theorem rankPrimes_complete : ∀ p ≤ 61, p.Prime → p%2=1 → p ∈ rankPrimes := by
  rw [rankPrimes_exact]
  intro p hp hprime hodd
  exact OMA.PrimeSieveBase.mem_smallPrimes hp hprime hodd

private def rankMask : ℕ := OMA.PrimeProgression.composite rankPrimes 11 0 1885

set_option maxRecDepth 100000 in
private def segs : List (ℕ × ℕ × ℕ × List Witness) :=
  [(11, 3, 1557, [(6,1,2), (11,1,3), (13,1,3), (17,1,4), (5,4,1), (21,1,5), (23,1,5), (26,1,6), (7,4,2), (33,1,7), (9,5,2), (18,3,4), (8,7,2), (31,2,6), (63,1,12), (15,5,3), (41,2,8), (43,2,8), (25,4,5), (12,9,2), (28,4,5), (112,1,19), (114,1,19), (16,8,3), (27,5,5), (48,3,9), (10,15,2), (76,2,13), (14,13,2), (46,4,8), (65,3,11), (103,2,17), (77,3,13), (81,3,13), (44,6,7), (29,12,5), (20,18,3), (34,12,6), (35,12,6), (145,3,22), (157,3,23), (121,4,18), (122,4,18), (265,2,39), (30,18,5), (42,13,7), (201,3,29), (69,9,10), (125,5,18), (324,2,46), (50,13,7), (169,4,24), (339,2,47), (19,38,3), (52,14,8), (61,12,9), (24,31,3), (53,15,8), (73,11,11), (163,5,24), (22,38,3), (95,9,14), (216,4,30), (54,17,8), (32,29,5), (58,16,9), (68,14,10), (60,16,9), (37,26,6), (104,10,14), (72,15,10), (123,9,16), (36,32,5), (173,7,24), (306,4,41), (106,12,15), (262,5,34), (92,15,13), (39,36,6), (38,37,6), (51,28,8), (305,5,40), (520,3,66), (321,5,41), (108,15,13), (71,23,8), (66,25,8), (118,14,15), (79,21,10), (119,14,15), (67,25,8), (129,13,16), (211,8,27), (213,8,27), (101,17,13), (75,23,9)]),
  (12, 864, 2560, [(96,18,12), (872,2,108), (877,2,108), (147,12,18), (444,4,56), (356,5,46), (259,7,32), (115,16,15), (97,19,13), (168,11,22), (89,21,12), (137,14,17), (647,3,81), (663,3,83), (668,3,83), (338,6,43), (49,45,7), (56,40,8), (78,31,8), (40,68,5), (57,48,7), (347,8,42), (215,13,25), (47,61,5), (80,36,9), (181,16,21), (164,18,19), (74,40,8), (424,7,51), (601,5,72), (55,57,6), (209,15,26), (131,24,16), (189,17,24), (179,18,22), (180,18,23), (148,22,19), (155,21,20), (142,23,18), (102,34,13), (193,18,24), (99,36,12), (275,13,33), (325,11,39), (140,26,17), (203,18,25), (176,21,21), (925,4,108), (64,58,7), (928,4,108), (59,63,7), (311,12,37), (45,83,5), (234,16,27), (312,12,37), (159,24,20), (182,21,22), (383,10,45), (491,8,56), (188,21,21), (396,10,46), (792,5,92), (572,7,67), (149,27,17), (507,8,59), (508,8,59), (83,49,10), (228,18,26), (316,13,37), (242,17,28), (516,8,60), (518,8,60), (208,20,23), (85,49,9), (521,8,60), (301,14,36), (856,5,98), (390,11,44), (392,11,45), (90,48,10), (310,14,35), (395,11,46), (725,6,83), (86,51,10), (134,33,16), (404,11,47), (171,26,20), (345,13,40), (499,9,58), (100,45,12), (98,46,12), (648,7,75), (93,49,11), (571,8,66), (576,8,67), (437,11,50)]),
  (13, 2413, 4587, [(965,5,110), (353,14,41), (550,9,64), (166,30,19), (501,10,57), (557,9,63), (629,8,72), (504,10,57), (509,10,58), (70,73,7), (570,9,65), (467,11,53), (289,18,33), (239,22,28), (170,31,20), (278,19,32), (183,29,22), (130,41,16), (105,51,13), (187,29,22), (133,41,16), (606,9,69), (473,12,54), (519,11,59), (136,42,15), (482,12,55), (980,6,108), (981,6,108), (331,18,37), (150,40,18), (1500,4,167), (94,64,11), (82,74,10), (296,21,34), (298,21,34), (421,15,47), (489,13,54), (402,16,44), (811,8,89), (813,8,90), (198,33,23), (386,17,44), (128,52,16), (165,41,19), (84,81,10), (379,18,43), (976,7,108), (1157,6,128), (884,8,97), (885,8,97), (88,82,8), (87,83,8), (382,19,41), (280,26,31), (672,11,75), (681,11,77), (938,8,105), (627,12,70), (755,10,84), (756,10,84), (253,30,27), (285,27,30), (243,32,25), (167,47,18), (874,9,97), (232,34,24), (300,27,33), (153,53,16), (281,29,31), (326,25,36), (292,28,33), (111,75,11), (420,20,47), (249,34,28), (409,21,47), (110,79,13), (223,39,25), (224,39,25), (463,19,52), (192,46,21), (141,63,15), (156,57,17), (377,24,42), (533,17,58), (62,147,7), (172,53,20), (218,42,25), (220,42,25), (308,31,33), (406,24,43), (337,29,36), (1400,7,148), (758,13,79), (548,18,57), (430,23,45), (283,35,30)]),
  (13, 5051, 5740, [(481,21,50), (676,15,71), (113,90,12), (261,39,27), (408,25,42), (680,15,70), (354,29,37), (428,24,44), (313,33,32), (370,28,37), (346,30,35), (135,77,14), (151,69,16), (282,37,29), (174,60,18), (498,21,51), (327,32,33), (524,20,54), (191,55,19), (206,51,21), (146,72,15), (229,46,23), (204,52,21), (272,39,28), (237,45,24), (255,42,26), (412,26,42), (219,49,22), (186,58,19), (109,99,11), (1366,8,143), (126,87,13), (479,23,50), (443,25,46), (227,49,22), (116,97,12), (143,79,14), (269,43,28), (416,28,45), (158,74,18), (441,27,49), (351,34,39), (152,79,16), (1367,9,143), (1241,10,132), (107,118,11), (154,82,16), (160,79,17), (706,18,73), (1864,7,192), (196,67,20), (1877,7,193), (1879,7,193), (490,27,49), (442,30,44), (1659,8,171), (132,104,13), (643,22,69), (214,67,24), (268,54,29), (537,27,59), (394,38,42), (139,108,16), (1713,9,173), (241,64,26), (1715,9,173), (258,60,27), (535,29,54), (162,96,17), (1041,15,106), (1042,15,106), (1962,8,197), (297,53,29), (277,57,27), (195,81,19), (120,132,12), (468,34,45), (210,76,20), (320,50,31), (302,53,29), (91,177,8), (246,66,23), (250,65,24), (362,45,35), (314,52,31), (355,46,36), (270,61,26), (475,35,49), (388,43,39), (453,37,46), (256,66,27), (264,64,28), (221,77,23), (465,37,49), (233,74,24), (413,42,44)]),
  (14, 8700, 8596, [(1450,12,146), (240,74,26), (226,79,25), (994,18,99), (124,146,14), (144,126,15), (117,159,9), (1356,14,138), (1117,17,114), (304,64,32), (333,59,34), (1406,14,144), (184,107,20), (257,77,27), (944,21,96), (1324,15,135), (197,101,21), (624,32,64), (1051,19,108), (558,36,57), (175,115,17), (263,77,26), (701,29,71), (1364,15,138), (178,115,17), (1140,18,116), (574,36,59), (414,50,43), (266,78,27), (771,27,79), (446,47,47), (450,48,45), (946,23,95), (1678,13,166), (911,24,91), (456,48,46), (510,43,51), (848,26,85), (291,76,28), (1312,17,128), (447,50,45), (531,43,54), (1907,12,186), (1917,12,189), (1466,16,144), (127,186,14), (138,175,12), (230,105,19), (212,114,18), (260,93,22), (185,131,15), (177,137,14), (1755,14,169), (988,25,94), (634,39,61), (604,41,59), (200,124,19), (861,29,84), (225,111,22), (385,65,38), (334,75,33), (783,32,76), (318,79,31), (375,67,37), (1399,18,137), (407,62,41), (526,48,52), (207,122,20), (352,72,35), (1335,19,131), (273,93,27), (530,48,53), (238,107,23), (287,89,29), (393,65,40), (366,70,37), (288,89,29), (759,34,74), (343,76,35), (276,95,28), (907,29,89), (784,34,77), (1590,17,152), (161,168,14), (1004,27,95), (254,113,25), (739,39,68), (703,41,65), (365,79,34), (1031,28,95), (608,48,56), (425,69,39), (890,33,82), (552,54,52), (1504,20,148), (290,104,27)]),
  (14, 15105, 11315, [(190,159,17), (231,132,23), (636,48,62), (986,31,96), (927,33,91), (903,34,89), (853,36,83), (740,42,72), (901,35,88), (1263,25,123), (860,37,85), (597,55,59), (236,141,25), (222,150,24), (615,55,57), (1414,24,132), (194,177,19), (528,66,47), (1936,18,180), (500,70,46), (1670,21,157), (1532,23,144), (1470,24,138), (542,66,53), (704,51,68), (1278,29,117), (248,153,22), (578,66,56), (682,56,65), (445,86,42), (618,62,59), (575,67,56), (363,107,35), (1996,20,186), (435,93,42), (637,64,64), (349,117,34), (731,56,73), (244,170,25), (368,113,38), (323,129,32), (422,99,43), (1998,21,185), (1088,39,100), (1577,27,142), (1423,30,129), (1298,33,117), (373,115,32), (1430,30,128), (1005,43,90), (397,109,35), (199,218,18), (315,138,29), (419,104,40), (502,87,46), (245,180,23), (1299,34,118), (942,47,83), (540,82,48), (1030,43,91), (1114,40,101), (666,67,60), (842,53,76), (451,99,40), (859,52,76), (799,56,71), (762,59,67), (644,70,57), (461,98,41), (1992,23,185), (997,46,91), (1914,24,178), (939,49,87), (1841,25,171), (1842,25,171), (1846,25,172), (1778,26,165), (1494,31,138), (1409,33,131), (1957,24,181), (802,59,75), (833,57,79), (709,67,67), (626,76,59), (405,118,37), (1544,31,142), (1408,34,131), (873,55,82), (789,61,74), (317,152,30), (503,96,48), (645,75,62), (381,127,37), (622,78,60), (284,171,27), (684,71,65)]),
  (14, 24354, 9882, [(369,132,36), (617,79,60), (588,83,56), (1883,26,175), (235,209,23), (247,199,24), (1611,31,148), (1515,33,139), (1391,36,126), (401,125,34), (1521,33,139), (1570,32,143), (1862,27,170), (202,249,17), (1801,28,164), (267,193,25), (818,63,75), (359,144,32), (1331,39,121), (1485,35,134), (765,68,68), (888,59,80), (417,126,39), (797,66,73), (1283,41,117), (892,59,81), (344,153,32), (702,75,65), (205,257,20), (879,60,80), (713,74,65), (600,88,56), (686,77,63), (669,79,62), (546,97,51), (384,138,35), (1153,46,106), (295,180,27), (1084,49,98), (932,57,85), (274,194,25), (389,137,35), (599,89,54), (763,70,69), (593,91,53), (436,124,39), (1646,33,156), (836,65,79), (350,156,30), (322,170,28), (293,187,25), (1415,39,134), (720,77,69), (711,78,68), (913,61,88), (900,62,87), (963,58,91), (1028,55,97), (930,61,89), (828,69,77), (937,61,86), (1006,57,92), (989,58,90), (625,92,58), (612,94,57), (299,193,29), (761,76,70), (630,92,59), (367,158,34), (924,63,83), (715,82,65), (1729,34,155), (307,193,28), (815,73,70), (1294,46,112), (693,86,61), (1013,59,87), (410,146,35), (832,72,72), (1547,39,135), (687,88,60), (1836,33,165), (1955,31,174), (868,70,75), (734,83,63), (717,85,61), (1672,37,148), (303,205,26), (1902,33,169), (286,224,23), (1021,64,92), (399,165,34), (549,121,52), (494,135,47), (517,129,49), (487,137,46)]),
  (14, 33634, 12563, [(251,268,24), (620,109,53), (914,74,78), (357,190,30), (252,270,21), (427,160,36), (358,191,31), (714,98,69), (512,137,48), (764,92,71), (690,102,64), (348,203,32), (589,121,55), (562,127,52), (329,217,31), (496,144,45), (1038,69,93), (1994,36,180), (719,100,63), (654,110,58), (1144,63,101), (688,105,60), (809,90,72), (736,99,66), (1302,56,114), (1017,72,91), (582,126,52), (573,128,52), (1439,51,129), (834,88,75), (1708,43,152), (875,84,79), (1472,50,132), (846,87,76), (866,85,77), (1798,41,158), (429,172,38), (459,161,41), (271,273,25), (418,178,38), (1034,72,92), (1020,73,90), (678,110,60), (957,79,84), (485,156,41), (371,205,31), (1463,52,129), (1337,57,118), (539,144,46), (455,171,37), (378,206,31), (376,208,31), (391,201,33), (1295,61,117), (919,86,84), (1216,65,111), (850,93,77), (1255,63,115), (1236,64,114), (1131,70,104), (1100,72,101), (374,212,34), (515,155,48), (929,86,85), (449,178,41), (646,124,61), (341,235,33), (587,137,54), (471,171,44), (732,111,65), (478,170,43), (1695,48,148), (1548,53,133), (1207,68,104), (1054,78,91), (936,88,80), (555,149,47), (466,178,39), (1979,42,169), (544,153,47), (1322,63,113), (1984,42,171), (918,91,79), (1523,55,131), (893,94,78), (1235,68,109), (1359,62,117), (454,187,39), (894,95,78), (372,229,33), (1496,57,129), (415,206,36), (1178,73,103), (1379,64,122), (332,267,32), (328,271,30)]),
  (15, 44888, 18273, [(1448,62,130), (699,129,60), (433,209,36), (1519,60,136), (1171,78,105), (438,210,42), (361,256,34), (1269,73,114), (1237,75,110), (553,169,49), (1126,83,100), (423,222,38), (870,108,78), (628,150,58), (403,234,38), (398,237,37), (484,195,45), (1325,72,114), (1737,55,148), (476,201,41), (738,130,61), (568,169,47), (584,165,48), (1581,61,135), (1307,74,112), (1844,53,159), (1812,54,156), (1152,85,99), (432,228,38), (1540,64,135), (1517,65,133), (560,177,47), (1950,51,167), (603,165,52), (527,189,45), (464,215,39), (1724,58,147), (1613,62,139), (364,275,31), (279,368,20), (1718,60,146), (1012,102,85), (434,238,37), (551,188,47), (951,111,80), (1705,62,145), (474,227,43), (661,163,59), (658,164,59), (1933,56,165), (470,231,42), (1229,89,104), (1177,93,98), (563,195,47), (1445,76,122), (596,185,51), (426,259,36), (1270,87,110), (953,116,84), (1814,61,154), (1912,58,163), (1340,83,113), (1326,84,113), (477,234,41), (1722,65,146), (1978,57,169), (1712,66,148), (1007,113,85), (506,225,43), (1524,75,129), (1412,81,120), (1794,64,153), (839,137,72), (1644,70,141), (1694,68,145), (1956,59,168), (934,124,79), (1507,77,126), (440,264,36), (727,160,62), (1444,81,124), (749,157,64), (1238,95,107), (697,169,59), (513,230,40), (662,179,55), (1925,62,167), (716,167,65), (564,214,51), (788,154,68), (1576,77,136), (773,157,67), (664,183,57), (1482,82,127), (1599,76,137), (966,126,82)]),
  (14, 60858, 15026, [(1242,98,106), (330,370,28), (1288,95,110), (1188,103,101), (651,188,56), (586,209,50), (1319,93,112), (858,143,73), (1227,100,105), (909,135,78), (1980,62,169), (841,146,72), (1949,63,166), (1890,65,161), (768,160,65), (754,163,64), (707,174,60), (1172,105,100), (899,137,77), (1839,67,157), (922,134,79), (847,146,72), (871,142,74), (923,134,78), (865,143,74), (457,271,38), (532,233,45), (649,191,55), (335,371,29), (336,372,28), (380,329,33), (556,225,49), (561,223,49), (309,405,27), (495,253,42), (1151,109,97), (1022,123,87), (1057,119,89), (906,139,76), (794,160,69), (743,171,65), (753,169,67), (590,216,53), (559,228,51), (538,237,49), (1681,76,143), (595,215,52), (579,221,51), (1629,79,138), (1195,108,100), (1113,116,93), (1009,128,84), (979,132,81), (851,152,71), (886,146,74), (780,166,65), (864,150,70), (712,183,59), (577,226,47), (751,175,65), (897,148,74), (522,255,42), (514,259,41), (689,197,59), (653,209,56), (933,147,78), (869,158,73), (541,256,44), (685,203,59), (679,205,59), (1132,123,99), (1056,132,91), (1025,136,88), (483,289,42), (1027,138,82), (776,183,61), (744,191,58), (718,198,56), (677,210,52), (983,145,79), (830,172,65), (823,174,67), (806,178,67), (534,269,42), (710,203,60), (1676,86,142), (1388,104,115), (1625,89,138), (1096,132,92), (1434,101,121), (567,256,48), (1938,75,166), (217,672,18), (1642,89,140), (876,167,72), (1244,119,109)]),
  (15, 74993, 25230, [(505,297,43), (838,181,70), (1265,120,105), (1370,111,114), (511,298,42), (803,190,66), (816,187,68), (614,249,50), (638,240,52), (1225,125,100), (1964,78,160), (631,243,53), (1704,90,140), (1300,118,109), (882,174,73), (656,234,54), (1348,114,111), (1166,132,98), (632,244,53), (1655,94,135), (1840,85,152), (1682,93,139), (1721,91,144), (1668,94,139), (1404,112,115), (611,258,48), (1584,100,131), (1368,116,113), (840,190,71), (1566,102,131), (1175,136,96), (1045,153,86), (1304,123,109), (737,218,61), (1362,118,112), (999,161,81), (969,166,79), (822,196,67), (926,174,76), (921,175,75), (1719,94,139), (1701,96,137), (1960,85,164), (1892,89,158), (1534,110,129), (439,386,39), (319,532,28), (1068,160,89), (342,500,28), (486,353,42), (787,219,65), (1793,99,149), (605,295,56), (633,282,58), (1394,130,116), (960,189,81), (955,190,81), (400,454,36), (1002,182,84), (1382,132,117), (652,280,54), (554,330,45), (488,375,39), (609,301,51), (448,410,36), (659,280,58), (915,202,80), (387,486,31), (1183,159,97), (1800,105,148), (1767,107,145), (800,237,64), (607,314,51), (619,308,51), (844,226,71), (1109,172,94), (536,357,46), (855,224,73), (1023,188,84), (1499,129,122), (948,204,77), (1899,102,154), (837,233,69), (692,282,55), (583,335,46), (941,208,79), (1058,185,89), (1316,149,108), (294,667,22), (1334,147,109), (1211,162,99), (1182,166,96), (777,253,65), (1245,158,103), (462,426,39), (760,259,64)]),
  (15, 98480, 23320, [(581,339,50), (616,320,53), (411,480,35), (460,429,39), (591,334,48), (857,231,69), (1040,191,82), (1929,103,154), (458,435,37), (1935,103,155), (1954,102,157), (1115,180,90), (889,226,72), (623,324,49), (1122,180,88), (1052,192,82), (1218,166,96), (1383,147,113), (757,269,60), (747,273,60), (592,345,48), (497,411,41), (1662,123,140), (1033,198,86), (1289,159,109), (728,282,61), (1369,150,116), (1276,161,107), (967,213,82), (1044,198,89), (1193,174,101), (1206,173,101), (1147,182,96), (1518,139,121), (1735,122,135), (1784,119,140), (1930,110,151), (671,317,54), (694,308,55), (1944,110,156), (621,346,45), (1660,130,135), (1711,127,143), (1461,149,121), (750,291,63), (1046,209,89), (340,643,29), (947,231,79), (1064,207,88), (1085,203,90), (1421,155,116), (691,319,56), (1918,115,156), (1212,182,98), (791,279,65), (724,305,59), (1250,177,101), (1258,176,103), (1744,127,142), (1641,135,134), (708,313,58), (1139,195,93), (1939,115,158), (1597,140,127), (722,310,60), (1365,164,109), (431,520,36), (1675,134,137), (1167,193,94), (683,331,53), (642,353,52), (1220,189,93), (1723,134,132), (1791,129,137), (1179,196,90), (635,364,48), (1086,213,84), (949,244,72), (1173,198,90), (493,472,36), (1372,170,107), (480,486,37), (1296,180,101), (1150,203,89), (1541,152,121), (1204,195,94), (1249,189,99), (1411,168,113), (1318,180,105), (1089,218,86), (805,295,65), (1931,123,157), (1653,144,136), (1689,141,139), (452,527,37), (1740,137,141)]),
  (16, 119744, 41559, [(1871,128,154), (580,417,47), (1805,134,146), (1509,161,122), (657,370,55), (1010,242,82), (1015,241,82), (1516,162,126), (1396,176,116), (1223,201,101), (1217,202,101), (1514,165,120), (655,391,49), (1657,155,130), (1095,235,87), (1866,138,145), (1626,159,127), (972,266,76), (1377,188,105), (1075,241,82), (1825,142,143), (1143,227,88), (674,385,52), (991,262,76), (804,323,60), (920,283,72), (1471,177,116), (812,321,62), (984,265,77), (752,347,58), (1347,194,108), (469,558,36), (1650,159,133), (1528,172,123), (1163,226,94), (745,354,60), (883,299,70), (917,288,73), (1989,134,165), (1853,144,155), (1451,184,120), (1458,184,117), (1595,172,127), (1542,179,121), (1076,257,83), (735,377,56), (1726,162,141), (472,595,41), (360,784,28), (721,396,54), (1345,214,108), (705,410,58), (545,532,46), (770,378,59), (1168,250,89), (1059,276,82), (1293,227,99), (543,541,43), (1282,230,99), (1190,248,91), (852,347,67), (1488,199,114), (801,372,61), (854,349,65), (881,344,74), (726,418,63), (769,395,63), (565,538,49), (1202,253,99), (786,388,64), (723,422,59), (1495,205,116), (1538,200,116), (1539,200,119), (1077,287,83), (1116,277,86), (1112,278,86), (1108,280,86), (1433,218,115), (729,431,57), (1261,250,104), (1256,251,103), (896,352,74), (1733,182,145), (1947,162,161), (862,366,71), (781,404,65), (1067,296,88), (1103,287,93), (993,319,84), (1032,307,86), (977,325,83), (1062,299,90), (1605,198,131), (975,326,81), (978,325,81)]),
  (15, 158979, 26952, [(807,394,69), (660,482,57), (569,560,50), (767,417,62), (1425,225,112), (1248,257,97), (808,397,63), (796,403,63), (733,438,58), (1608,200,127), (492,655,37), (1738,186,140), (523,620,45), (1827,178,145), (817,404,65), (610,542,49), (1511,219,117), (1392,238,109), (1073,309,83), (1588,209,124), (1545,215,121), (1464,227,113), (1305,255,103), (971,343,76), (863,386,68), (1371,243,108), (1104,302,87), (1863,179,146), (1380,242,108), (1506,222,121), (1301,257,104), (1267,264,102), (1530,219,119), (696,484,55), (1037,326,79), (829,408,62), (1833,185,142), (1750,194,137), (1180,288,92), (1453,234,117), (790,431,63), (1456,234,116), (585,583,46), (1673,204,131), (1251,273,98), (1568,218,124), (1036,330,82), (1900,180,149), (1880,182,148), (1306,262,102), (1876,183,149), (1999,172,157), (1943,177,153), (1821,189,145), (1679,205,133), (1582,219,123), (821,422,64), (1274,272,99), (1520,228,119), (695,500,56), (670,519,53), (1633,213,130), (1279,272,101), (742,469,58), (1024,340,81), (1666,209,133), (970,359,77), (1924,181,152), (1417,246,112), (1441,242,114), (1357,257,108), (1395,250,111), (1848,189,149), (1407,249,115), (1483,237,119), (1185,297,95), (1748,203,133), (529,675,42), (904,395,74), (547,657,37), (1575,229,123), (1352,267,107), (1039,348,82), (1669,217,133), (1820,199,145), (1685,215,136), (1481,245,121), (843,431,69), (1594,228,128), (1560,233,126), (867,420,70), (1091,334,88), (1102,331,87), (825,443,67), (1314,280,92), (598,618,44)]),
  (16, 185691, 34347, [(1986,187,156), (640,582,50), (1437,260,114), (1725,218,131), (1614,233,123), (793,475,61), (1438,262,111), (650,580,48), (613,617,49), (594,637,47), (1035,367,78), (1011,378,80), (1691,226,133), (1297,295,105), (1158,331,93), (1753,222,144), (1602,243,133), (1069,365,89), (1254,314,93), (1291,305,96), (1317,299,98), (1208,326,90), (985,400,73), (1579,253,118), (880,456,65), (1262,318,93), (987,407,74), (1981,203,148), (1889,213,142), (1169,347,90), (1731,235,136), (1710,238,137), (895,455,73), (935,436,75), (1651,247,131), (1781,229,140), (774,527,61), (1082,377,86), (1606,254,127), (819,499,65), (641,638,51), (1513,271,115), (1804,228,140), (1687,244,131), (931,450,72), (566,743,42), (785,536,60), (1203,351,94), (1026,414,76), (912,468,70), (1053,406,79), (1977,217,162), (1210,357,100), (958,451,78), (1460,296,118), (1092,400,80)]),
  (12, 222336, 2301, [(772,576,54), (525,850,37), (798,560,59)]),
  (15, 227840, 21170, [(1280,356,97), (1160,393,88), (1564,292,115), (1927,237,139), (1667,274,123), (902,510,67), (1760,263,138), (1197,390,95), (1559,300,125), (968,485,78), (826,573,67), (748,633,60), (1246,383,95), (1016,470,81), (1162,411,90), (1133,423,87), (1048,458,81), (1094,440,84), (1003,480,77), (673,723,54), (1462,333,114), (1252,389,99), (1120,436,88), (998,490,77), (1897,258,146), (1346,367,106)]),
  (13, 251856, 4869, [(1272,396,99), (990,511,72), (1155,438,84), (1142,443,84), (1446,350,110), (1868,271,142), (1699,298,129), (1630,312,124)]),
  (12, 258860, 2774, [(1849,280,141), (995,521,76), (1610,322,123)]),
  (14, 264120, 15654, [(1136,465,85), (1014,521,77), (1098,483,81), (1341,397,100), (1952,275,145), (992,543,73), (1123,484,81), (1552,351,116), (1561,349,116), (1047,521,78), (1146,476,87), (1268,431,97), (1569,349,121), (1228,446,94), (1353,405,104), (766,717,58), (1473,374,112), (1752,315,132), (1643,336,123), (814,679,64), (898,619,68), (891,625,64)]),
  (15, 283693, 24193, [(1885,301,148), (1529,372,120), (1928,297,145), (887,646,64), (1671,343,125), (1921,299,145), (1239,464,96), (1310,439,101), (1315,438,101), (1680,343,127), (1497,385,113), (1736,332,133), (1060,544,81), (1734,333,131), (1424,406,108), (1574,368,121), (1609,360,124), (1018,569,79), (1587,365,122), (1373,422,107), (1403,415,105), (1344,435,109), (1191,491,97), (1196,489,98), (1001,588,69), (954,617,67), (950,620,66), (1087,542,77), (698,845,49), (1070,553,82), (1828,324,142), (1550,384,114), (782,762,60), (1632,367,123), (945,634,71), (1465,409,111), (1385,433,105), (1619,371,123), (1273,473,97), (1901,317,142), (1970,308,149), (778,780,60), (1130,538,86), (1061,573,82), (1194,510,91), (1803,338,134), (1277,478,98), (831,738,62)]),
  (15, 310236, 30659, [(824,753,60), (1758,353,129), (1810,344,130), (1976,316,141), (1972,317,139), (940,666,66), (1480,423,104), (1826,343,132), (1859,337,136), (1381,454,96), (1875,335,137), (1779,355,137), (675,938,51), (602,1053,48), (810,784,61), (849,748,64), (1029,621,75), (1732,369,126), (952,676,75), (1111,580,86), (1857,347,145), (1074,600,83), (1622,398,123), (1436,450,107), (1443,449,104), (795,815,59), (1418,457,103), (1363,478,105), (1612,405,119), (1491,438,110), (1390,471,101), (1055,622,78), (1313,503,98), (700,947,54), (1000,663,77), (916,724,71), (1727,385,125), (1858,360,139), (1459,459,110), (1260,533,96), (1065,631,81), (1124,598,83), (1072,628,81), (1802,374,132), (1698,397,125), (1522,443,112), (1536,439,113), (943,720,74)]),
  (16, 343791, 64387, [(1498,459,109), (667,1031,49), (1479,465,108), (1454,473,106), (1990,347,148), (1909,363,142), (1489,466,111), (1071,648,82), (962,726,67), (1941,361,148), (1915,366,146), (1118,628,89), (1878,374,144), (1873,375,144), (1973,356,153), (1639,429,127), (1604,441,123), (1527,464,113), (961,740,70), (639,1113,46), (1440,494,105), (1746,408,127), (1079,662,79), (1019,701,75), (1624,443,125), (1831,396,133), (1232,589,91), (1093,664,82), (1176,619,85), (1665,438,123), (1720,424,127), (1420,514,103), (1097,666,82), (1128,648,83), (1851,395,138), (1648,445,122), (1884,390,141), (1537,480,113), (1135,652,82), (1164,638,78), (820,909,58), (1623,462,122), (1080,696,81), (665,1133,53), (1683,451,129), (1338,568,101), (1475,516,113), (1585,481,121), (1428,534,110), (1374,555,106), (1714,445,132), (1690,453,127), (1616,474,120), (1192,643,87), (1049,731,76), (1563,491,117), (905,848,68), (1508,509,113), (1271,604,95), (1127,682,84), (1589,485,115), (741,1047,53), (1205,644,90), (1083,717,81), (1393,558,104), (1898,410,143), (1219,640,94), (1449,543,109), (1457,541,109), (1397,565,103), (1811,436,135), (1234,640,90), (1688,468,126), (1904,415,144), (1855,426,140), (1664,475,125), (827,957,61), (1656,478,124), (1636,485,125), (1376,577,104), (1339,593,100), (1361,584,101), (835,952,64), (1141,697,86), (775,1035,55), (996,810,71), (1222,662,93), (1492,543,110), (1398,580,102), (1066,761,78), (1607,505,117)]),
  (15, 409365, 18205, [(779,1051,59), (1101,745,84), (1596,515,125), (1349,610,103), (1303,634,92), (1184,698,83), (1389,595,100), (1224,677,91), (1429,584,102), (1329,628,94), (1971,424,142), (1469,570,105), (1593,526,118), (1783,470,131), (1757,477,129), (1266,662,91), (1259,666,91), (1823,460,133), (1170,718,87), (1558,542,114), (1551,546,116), (1230,689,89), (1209,701,87), (1770,479,129), (1565,542,115), (1081,785,81), (1154,737,80), (1134,751,79), (845,1009,59)]),
  (13, 433202, 4336, [(1358,638,103), (1284,675,99), (1775,490,125)]),
  (14, 440430, 13995, [(1253,703,91), (1824,484,134), (1780,496,131), (1663,531,122), (1285,693,96), (1330,672,98), (1213,738,90), (1874,479,131), (1320,685,102), (1311,690,102), (1138,795,88), (730,1242,58)]),
  (15, 456940, 26081, [(1240,737,89), (1432,639,106), (1572,583,115), (1455,632,106), (1787,519,128), (1869,498,134), (1323,707,93), (1535,610,110), (1484,631,106), (1477,634,105), (1321,709,94), (956,980,67), (1754,538,121), (1854,509,129), (1926,490,134), (1772,533,123), (1697,557,119), (1501,630,106), (1932,491,139), (1533,619,113), (910,1045,65), (1562,609,112), (1050,906,74), (1333,718,95), (1119,859,84), (1105,870,83), (1309,735,95)]),
  (12, 490112, 2728, [(1792,547,127), (1110,885,78)]),
  (13, 495263, 5053, [(1405,705,100), (1649,601,118), (1549,640,111), (1684,589,120), (1221,814,91), (1199,830,89), (964,1035,69)]),
  (14, 506636, 13972, [(1281,791,92), (1215,834,88), (1378,741,99), (1747,585,127), (1442,710,106), (973,1054,70), (1159,885,82), (1174,874,85), (1137,909,82), (1856,558,129), (1426,727,99)]),
  (14, 525575, 11873, [(1749,601,124), (1555,676,107), (1187,886,82), (1652,638,119), (1974,537,140), (1860,570,131), (1186,900,89), (1148,931,84), (1201,892,83)]),
  (14, 540897, 10987, [(1806,599,125), (1598,677,113), (1822,594,126), (1763,617,127), (908,1207,63), (1993,550,140), (1818,603,129), (982,1121,72)]),
  (14, 563822, 15154, [(1751,644,127), (1923,588,142), (1940,583,144), (1350,838,101), (1531,742,106), (1233,922,84), (1510,756,103), (1835,623,126), (1865,613,128), (1934,595,141), (1474,781,103), (1776,649,131)]),
  (14, 582000, 8920, [(1129,1031,79), (1557,748,110), (1592,732,113), (1628,716,117), (1634,716,115), (1290,912,97), (1264,932,97)]),
  (15, 594448, 18315, [(1402,848,101), (1275,933,93), (1413,842,103), (1214,981,88), (1189,1002,86), (746,1605,51), (1435,835,101), (1739,690,118), (1257,955,88), (1795,671,121), (1502,806,113), (1961,618,145), (1008,1208,69), (1419,860,97), (1645,742,115)]),
  (13, 615779, 4456, [(1886,653,125), (1386,892,101)]),
  (13, 622411, 4589, [(1942,641,142), (1375,909,90)]),
  (14, 629591, 12365, [(1771,711,121), (1617,779,112), (1231,1025,88), (1837,690,134), (1327,961,94), (1161,1101,82), (1816,704,130)]),
  (14, 646002, 8729, [(1709,756,120), (1638,793,119), (1063,1222,77), (1686,772,118), (1546,844,107)]),
  (12, 657737, 3078, [(1583,831,114), (1490,884,106)]),
  (14, 665242, 12512, [(974,1366,70), (1493,895,108), (1343,995,95), (1717,779,126), (1427,942,96), (1043,1289,71), (1620,830,110), (1416,950,97), (1422,947,97), (1467,921,104)]),
  (14, 680022, 8686, [(1764,771,128), (1090,1248,77), (1702,800,119), (1809,755,130), (1700,806,118), (1336,1028,95), (1243,1105,88)]),
  (12, 703028, 3792, [(1913,735,135), (1893,743,135), (1743,807,124), (1198,1177,88)]),
  (12, 709934, 2995, [(1997,711,140)]),
  (13, 715096, 7834, [(1181,1211,87), (1807,792,135), (1401,1022,103), (1078,1329,80), (1287,1116,89), (1387,1037,95), (1106,1302,76), (1742,827,121)]),
  (11, 725340, 1649, [(1099,1320,77)]),
  (11, 731620, 1748, [(1165,1256,83)]),
  (14, 739212, 9722, [(1832,807,132), (1919,773,133), (1476,1011,106), (878,1703,62)]),
  (14, 752712, 12751, [(1896,794,136), (1554,970,112), (1332,1134,94), (1906,795,132), (1226,1239,82), (1200,1266,81), (1447,1055,99)]),
  (12, 768740, 2423, [(1615,952,113)]),
  (12, 776075, 2775, [(1850,839,134)]),
  (14, 796461, 8335, [(1969,809,139), (1777,898,120), (1658,965,125), (1384,1160,94)]),
  (12, 808944, 3090, [(1774,912,127), (1773,913,123), (959,1688,68), (1342,1207,92)]),
  (12, 828160, 2759, [(1567,1057,103), (1601,1035,104)]),
  (13, 842188, 6260, [(1354,1244,98), (1410,1196,94), (1121,1509,79), (1728,979,120)]),
  (11, 852390, 1661, [(1107,1540,78)]),
  (12, 857906, 2954, [(1631,1052,113), (1505,1141,104)]),
  (12, 866286, 3128, [(1292,1341,88), (1967,881,133)]),
  (12, 877014, 2682, [(1788,981,118)]),
  (14, 882684, 10680, [(1486,1188,104), (1756,1006,123), (1145,1550,78), (1891,941,134), (1308,1363,91)]),
  (13, 918216, 6540, [(1872,981,123), (1845,999,128), (1526,1209,109)]),
  (14, 927518, 9386, [(1963,945,139), (1578,1176,111), (1693,1097,118), (1618,1151,117), (1328,1408,91)]),
  (12, 944810, 2649, [(1766,1070,122)]),
  (13, 950428, 6989, [(1819,1045,120), (1571,1210,103), (1512,1261,110), (1894,1008,134), (1815,1052,128)]),
  (12, 960120, 2858, [(1905,1008,131)]),
  (13, 965063, 7838, [(1487,1298,100), (1478,1306,100), (1937,998,130), (1991,971,134), (1573,1234,113)]),
  (12, 983947, 2432, [(1621,1214,105)]),
  (11, 995609, 1723, [(1149,1733,81)]),
  (12, 1009435, 2865, [(1910,1057,134)]),
  (12, 1022485, 2679, [(1786,1145,118)]),
  (11, 1033865, 2033, [(1355,1526,94)]),
  (12, 1054435, 2595, [(1730,1219,116)]),
  (13, 1059944, 4726, [(1881,1127,125), (1543,1377,109)]),
  (13, 1072456, 5326, [(1741,1232,115), (1553,1385,109)]),
  (14, 1099979, 11229, [(1959,1123,136), (1703,1293,118), (1847,1193,129), (1637,1348,118), (1834,1204,126), (1965,1128,129), (1647,1346,106)]),
  (12, 1120208, 4088, [(1696,1321,116), (1796,1249,125)]),
  (12, 1131312, 2720, [(1813,1248,127)]),
  (13, 1138160, 7666, [(1640,1388,108), (1431,1592,92), (1782,1283,122)]),
  (13, 1156199, 7235, [(1958,1181,126), (1982,1171,132)]),
  (12, 1165917, 2791, [(1861,1253,131)]),
  (12, 1173441, 2696, [(1797,1306,124)]),
  (12, 1199813, 2962, [(1975,1215,133)]),
  (12, 1208970, 2993, [(1995,1212,137)]),
  (12, 1214057, 2981, [(1987,1222,130)]),
  (12, 1237626, 2516, [(1677,1476,112)]),
  (12, 1247573, 2977, [(1985,1257,134)]),
  (12, 1254713, 2641, [(1761,1425,122)]),
  (12, 1266449, 2815, [(1817,1394,118), (1706,1485,112)]),
  (12, 1278930, 2874, [(1916,1335,133)]),
  (12, 1283863, 2842, [(1895,1355,130)]),
  (13, 1294188, 7203, [(1988,1302,131), (1468,1764,96), (1790,1450,120), (1911,1359,127)]),
  (14, 1319544, 9711, [(1968,1341,136), (1762,1498,122), (1654,1600,112), (1125,2355,78), (1635,1623,117)]),
  (13, 1337875, 4499, [(1946,1375,133), (1887,1418,128), (1452,1846,98)]),
  (12, 1347060, 2574, [(1716,1570,117)]),
  (12, 1360776, 2883, [(1922,1416,124), (1799,1513,116)]),
  (12, 1389000, 2778, [(1852,1500,122)]),
  (12, 1400800, 2400, [(1600,1751,113)]),
  (11, 1425348, 1734, [(1156,2466,77)]),
  (12, 1442467, 2379, [(1586,1819,107)]),
  (12, 1456071, 2561, [(1707,1706,112)]),
  (12, 1467213, 2855, [(1903,1542,136)]),
  (12, 1527692, 2638, [(1759,1737,117)]),
  (13, 1533105, 6415, [(1953,1570,137), (1360,2261,95)]),
  (13, 1563264, 5736, [(1888,1656,129), (1867,1676,125), (2000,1566,129)]),
  (13, 1590176, 6216, [(1603,1984,112), (1948,1633,134), (1966,1621,135)]),
  (12, 1608126, 3090, [(1556,2067,104), (1503,2141,100)]),
  (12, 1614544, 2712, [(1808,1786,121)]),
  (12, 1633162, 2386, [(1591,2053,106)]),
  (12, 1677390, 2805, [(1870,1794,114)]),
  (12, 1704950, 2288, [(1525,2236,108)]),
  (13, 1727719, 6394, [(1247,2771,81), (1765,1962,116)]),
  (12, 1760705, 2618, [(1745,2018,108)]),
  (13, 1786560, 6740, [(1920,1861,127), (1580,2267,105)]),
  (12, 1801727, 2653, [(1769,2037,121)]),
  (12, 1806626, 2927, [(1951,1852,131)]),
  (11, 1821619, 1929, [(1286,2833,85)]),
  (12, 1841400, 2511, [(1674,2200,109)]),
  (12, 1905167, 2492, [(1661,2294,113)]),
  (12, 1988946, 2538, [(1692,2351,106)]),
  (11, 2024474, 2026, [(1351,2997,86)]),
  (13, 2061329, 6943, [(1983,2079,132), (1908,2165,116)]),
  (12, 2076940, 2757, [(1838,2260,123)]),
  (12, 2093793, 2917, [(1945,2153,132)]),
  (12, 2103135, 2823, [(1882,2235,124)]),
  (12, 2253645, 2745, [(1830,2463,112)]),
  (12, 2300654, 2684, [(1789,2572,116)]),
  (12, 2461056, 2652, [(1768,2784,116)]),
  (12, 2665026, 2441, [(1627,3276,109)]),
  (12, 2879688, 2764, [(1843,3125,117)]),
  (12, 3224527, 2744, [(1829,3526,121)]),
  (12, 3364725, 2678, [(1785,3770,115)])]

private def segOK : ℕ × ℕ × ℕ × List Witness → Bool
  | (d, b, w, rows) => decide (w < 2 ^ d) && decide (2 * (b + w) ≤ (2595 + 1) ^ 2) &&
      rows.all (check b w (OMA.PrimeProgression.composite primes d b w) rankMask)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem segs_ok (i : ℕ) (hi : i < 131) : segOK (segs.getD i (0, 0, 0, [])) = true := by
  interval_cases i <;> decide +kernel

private theorem segs_ok' : ∀ s ∈ segs, segOK s = true := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have := segs_ok i (hi.trans_eq rfl)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

private def allRows : List Witness := segs.flatMap (·.2.2.2)

private theorem allCorrect : ∀ r ∈ allRows, Witness.correct r := by
  intro r hr
  obtain ⟨⟨d, b, w, rows⟩, hs, hr⟩ := List.mem_flatMap.1 hr
  have h := segs_ok' _ hs
  simp only [segOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact sound primes_prime primes_complete rankPrimes_prime rankPrimes_complete h.1.1 h.1.2
    (List.all_eq_true.1 h.2 r hr)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def coverage : PLift (rowBits allRows = ((1 <<< 1996)-1) <<< 5) := ⟨by decide +kernel⟩

private theorem intervalBit {start len n : ℕ} (hlo : start ≤ n) (hhi : n-start < len) :
    ((((1 : ℕ) <<< len)-1) <<< start).testBit n = true := by
  rw [Nat.testBit_shiftLeft]
  simp only [hlo,decide_true,Bool.true_and,Nat.shiftLeft_eq,Nat.one_mul]
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hhi

theorem three_intervals (n : ℕ) (hn : 4<n) (hmax : n≤2000) :
    ∃ r ∈ allRows, r.1=n ∧ Witness.correct r := by
  have flag : (rowBits allRows).testBit n = true := by
    rw [coverage.down]
    exact intervalBit (by omega) (by omega)
  obtain ⟨r,hr,eq⟩ := rowBits_member.mp flag
  exact ⟨r,hr,eq,allCorrect r hr⟩

end OMA.PrimeIntervalTriple

theorem OMA.solution : OMA.R_OeisA238281_conjecture_3_R1.H1 := by
  intro n hn hmax
  obtain ⟨row, _, hn', proof⟩ := OMA.PrimeIntervalTriple.three_intervals n hn hmax
  obtain ⟨m,k,c⟩ := row
  change m=n at hn'
  subst m
  exact ⟨k,proof⟩