import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H2_R1
import Mathlib

open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H2_R1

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

/-! Trial division for the primes that mark odd composite slots. -/
namespace OMA.PrimeRoster

private def checks (q : ℕ) : Bool :=
  decide (3≤q ∧ q%2=1) &&
  (List.range' 3 49).all (fun k => decide (q≤k ∨ q%k≠0))

def smallPrimes (bound : ℕ) : List ℕ :=
  (List.range (bound+1)).filter checks

theorem mem_smallPrimes {q bound : ℕ} (hq : q≤bound) (prime : q.Prime) (odd : q%2=1) :
    q ∈ smallPrimes bound := by
  unfold smallPrimes checks
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by omega, ⟨by have := prime.two_le; omega,odd⟩, ?_⟩
  intro k hk
  have lower : 3≤k := (List.mem_range'_1.mp hk).1
  by_cases h : q≤k
  · exact Or.inl h
  · right
    intro zero
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero zero) (by omega) (by omega) prime

theorem prime_of_mem_smallPrimes {q bound : ℕ} (boundSmall : bound≤2702)
    (member : q ∈ smallPrimes bound) : q.Prime := by
  unfold smallPrimes checks at member
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at member
  obtain ⟨within,⟨large,odd⟩,all⟩ := member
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
  have psmall : p≤51 := by
    by_contra! ht
    have hpow : 52^2≤p^2 := Nat.pow_le_pow_left ht 2
    have hl := Nat.minFac_sq_le_self (by omega : 0<q) hn
    change p^2≤q at hl
    omega
  have lt : p<q := (Nat.not_prime_iff_minFac_lt (by omega : 2≤q)).mp hn
  have hb : p ∈ List.range' 3 49 := List.mem_range'_1.mpr ⟨plarge,by omega⟩
  exact (all p hb).elim (fun h => (Nat.not_le_of_lt lt) h) (fun h => h (Nat.mod_eq_zero_of_dvd dvd))

end OMA.PrimeRoster

open OMA.PrimePopulation OMA.PrimeProgression

private def basePrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699]

private def rosterEquality : PLift (OMA.PrimeRoster.smallPrimes 2702 = basePrimes) :=
  ⟨by decide +kernel⟩

private theorem baseComplete : ∀ p ≤ 2702, p.Prime → p%2=1 → p∈basePrimes := by
  intro p hp prime odd
  rw [← rosterEquality.down]
  exact OMA.PrimeRoster.mem_smallPrimes hp prime odd

private theorem bounds_from_counts {rows : List Row}
    (h : ∀ row ∈ rows, 2 ≤ row.1 ∧ row.2.2.1 ≤ 1+oddCount ((row.1+1)/2)) :
    ∀ row ∈ rows, row.2.2.1 ≤ row.1.primeCounting := by
  intro row hr
  have hrow := h row hr
  exact hrow.2.trans (oddCount_le_primeCounting hrow.1 (le_refl _))

private theorem dispatchLower
    (check00 : ∀ row ∈ (Classical.choose chunk000_data), row.2.2.1 ≤ row.1.primeCounting)
    (check01 : ∀ row ∈ (Classical.choose chunk001_data), row.2.2.1 ≤ row.1.primeCounting)
    (check02 : ∀ row ∈ (Classical.choose chunk002_data), row.2.2.1 ≤ row.1.primeCounting)
    (check03 : ∀ row ∈ (Classical.choose chunk003_data), row.2.2.1 ≤ row.1.primeCounting)
    (check04 : ∀ row ∈ (Classical.choose chunk004_data), row.2.2.1 ≤ row.1.primeCounting)
    (check05 : ∀ row ∈ (Classical.choose chunk005_data), row.2.2.1 ≤ row.1.primeCounting)
    (check06 : ∀ row ∈ (Classical.choose chunk006_data), row.2.2.1 ≤ row.1.primeCounting)
    (check07 : ∀ row ∈ (Classical.choose chunk007_data), row.2.2.1 ≤ row.1.primeCounting)
    (check08 : ∀ row ∈ (Classical.choose chunk008_data), row.2.2.1 ≤ row.1.primeCounting)
    (check09 : ∀ row ∈ (Classical.choose chunk009_data), row.2.2.1 ≤ row.1.primeCounting)
    (check10 : ∀ row ∈ (Classical.choose chunk010_data), row.2.2.1 ≤ row.1.primeCounting)
    (check11 : ∀ row ∈ (Classical.choose chunk011_data), row.2.2.1 ≤ row.1.primeCounting)
    (check12 : ∀ row ∈ (Classical.choose chunk012_data), row.2.2.1 ≤ row.1.primeCounting)
    (check13 : ∀ row ∈ (Classical.choose chunk013_data), row.2.2.1 ≤ row.1.primeCounting)
    (check14 : ∀ row ∈ (Classical.choose chunk014_data), row.2.2.1 ≤ row.1.primeCounting)
    (check15 : ∀ row ∈ (Classical.choose chunk015_data), row.2.2.1 ≤ row.1.primeCounting)
    (check16 : ∀ row ∈ (Classical.choose chunk016_data), row.2.2.1 ≤ row.1.primeCounting)
    (check17 : ∀ row ∈ (Classical.choose chunk017_data), row.2.2.1 ≤ row.1.primeCounting)
    (check18 : ∀ row ∈ (Classical.choose chunk018_data), row.2.2.1 ≤ row.1.primeCounting)
    (check19 : ∀ row ∈ (Classical.choose chunk019_data), row.2.2.1 ≤ row.1.primeCounting)
    (check20 : ∀ row ∈ (Classical.choose chunk020_data), row.2.2.1 ≤ row.1.primeCounting)
    (check21 : ∀ row ∈ (Classical.choose chunk021_data), row.2.2.1 ≤ row.1.primeCounting)
    (check22 : ∀ row ∈ (Classical.choose chunk022_data), row.2.2.1 ≤ row.1.primeCounting)
    (check23 : ∀ row ∈ (Classical.choose chunk023_data), row.2.2.1 ≤ row.1.primeCounting)
    (check24 : ∀ row ∈ (Classical.choose chunk024_data), row.2.2.1 ≤ row.1.primeCounting)
    (check25 : ∀ row ∈ (Classical.choose chunk025_data), row.2.2.1 ≤ row.1.primeCounting)
    (check26 : ∀ row ∈ (Classical.choose chunk026_data), row.2.2.1 ≤ row.1.primeCounting)
    (check27 : ∀ row ∈ (Classical.choose chunk027_data), row.2.2.1 ≤ row.1.primeCounting)
    (check28 : ∀ row ∈ (Classical.choose chunk028_data), row.2.2.1 ≤ row.1.primeCounting)
    (check29 : ∀ row ∈ (Classical.choose chunk029_data), row.2.2.1 ≤ row.1.primeCounting)
    (check30 : ∀ row ∈ (Classical.choose chunk030_data), row.2.2.1 ≤ row.1.primeCounting)
    (check31 : ∀ row ∈ (Classical.choose chunk031_data), row.2.2.1 ≤ row.1.primeCounting)
    (check32 : ∀ row ∈ (Classical.choose chunk032_data), row.2.2.1 ≤ row.1.primeCounting)
    (check33 : ∀ row ∈ (Classical.choose chunk033_data), row.2.2.1 ≤ row.1.primeCounting)
    (check34 : ∀ row ∈ (Classical.choose chunk034_data), row.2.2.1 ≤ row.1.primeCounting) : H1 := by
  unfold H1
  rw [Classical.choose_spec lowerRows_data]
  exact List.forall_mem_append.mpr ⟨check00,List.forall_mem_append.mpr ⟨check01,List.forall_mem_append.mpr ⟨check02,List.forall_mem_append.mpr ⟨check03,List.forall_mem_append.mpr ⟨check04,List.forall_mem_append.mpr ⟨check05,List.forall_mem_append.mpr ⟨check06,List.forall_mem_append.mpr ⟨check07,List.forall_mem_append.mpr ⟨check08,List.forall_mem_append.mpr ⟨check09,List.forall_mem_append.mpr ⟨check10,List.forall_mem_append.mpr ⟨check11,List.forall_mem_append.mpr ⟨check12,List.forall_mem_append.mpr ⟨check13,List.forall_mem_append.mpr ⟨check14,List.forall_mem_append.mpr ⟨check15,List.forall_mem_append.mpr ⟨check16,List.forall_mem_append.mpr ⟨check17,List.forall_mem_append.mpr ⟨check18,List.forall_mem_append.mpr ⟨check19,List.forall_mem_append.mpr ⟨check20,List.forall_mem_append.mpr ⟨check21,List.forall_mem_append.mpr ⟨check22,List.forall_mem_append.mpr ⟨check23,List.forall_mem_append.mpr ⟨check24,List.forall_mem_append.mpr ⟨check25,List.forall_mem_append.mpr ⟨check26,List.forall_mem_append.mpr ⟨check27,List.forall_mem_append.mpr ⟨check28,List.forall_mem_append.mpr ⟨check29,List.forall_mem_append.mpr ⟨check30,List.forall_mem_append.mpr ⟨check31,List.forall_mem_append.mpr ⟨check32,List.forall_mem_append.mpr ⟨check33,check34⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem segStep {b w c d : ℕ} (hs : c ≤ oddCount b) (hw : w < 2 ^ 18) (hp : w ≤ 32 * 2 ^ 11)
    (cap : 2 * (b + w) ≤ (2702 + 1) ^ 2) (g : checkedSegment basePrimes 18 11 b w = d) : c + d ≤ oddCount (b + w) := by
  have h := checkedSegment_add baseComplete (markDepth := 18) (popDepth := 11) (base := b) (width := w) (current := c) hw hp cap hs
  rwa [g] at h

private theorem chunkStep {rows : List Row} {b w c x y c' z : ℕ} (hs : c ≤ oddCount b) (hw : w < 2 ^ 18)
    (cap : 2 * (b + w) ≤ (2702 + 1) ^ 2) (g : checkRows b w (composite basePrimes 18 b w) 0 c rows = true)
    (last : (x, y, c' + 1, z) ∈ rows) :
    (∀ row ∈ rows, row.2.2.1 ≤ row.1.primeCounting) ∧ c' ≤ oddCount ((x + 1) / 2) := by
  have counts := checkRows_counts baseComplete (markDepth := 18) (base := b) (width := w) hw cap rows (left := 0) (count := c) hs g
  exact ⟨fun row hr => (counts row hr).2.trans (oddCount_le_primeCounting (counts row hr).1 le_rfl),
    by have := (counts _ last).2; dsimp only at this; omega⟩


private def s0 := segStep (b := 0) (w := 65536) (c := 0) (d := 12250) (Nat.zero_le _) (by decide) (by decide) (by decide)
  (by decide +kernel)

private def s1 := segStep (w := 65536) (d := 10749) s0 (by decide) (by decide) (by decide) (by decide +kernel)

private def s2 := segStep (w := 65536) (d := 10335) s1 (by decide) (by decide) (by decide) (by decide +kernel)

private def s3 := segStep (w := 65536) (d := 10055) s2 (by decide) (by decide) (by decide) (by decide +kernel)

private def s4 := segStep (w := 65536) (d := 9838) s3 (by decide) (by decide) (by decide) (by decide +kernel)

private def s5 := segStep (w := 65536) (d := 9718) s4 (by decide) (by decide) (by decide) (by decide +kernel)

private def s6 := segStep (w := 65536) (d := 9601) s5 (by decide) (by decide) (by decide) (by decide +kernel)

private def s7 := segStep (w := 65536) (d := 9478) s6 (by decide) (by decide) (by decide) (by decide +kernel)

private def s8 := segStep (w := 65536) (d := 9440) s7 (by decide) (by decide) (by decide) (by decide +kernel)

private def s9 := segStep (w := 65536) (d := 9321) s8 (by decide) (by decide) (by decide) (by decide +kernel)

private def s10 := segStep (w := 65536) (d := 9270) s9 (by decide) (by decide) (by decide) (by decide +kernel)

private def s11 := segStep (w := 65536) (d := 9212) s10 (by decide) (by decide) (by decide) (by decide +kernel)

private def s12 := segStep (w := 65536) (d := 9145) s11 (by decide) (by decide) (by decide) (by decide +kernel)

private def s13 := segStep (w := 34132) (d := 4701) s12 (by decide) (by decide) (by decide) (by decide +kernel)

private def k0 := chunkStep (rows := Classical.choose chunk000_data) (w := 23326) (x := 1818852) (y := 1819665) (c' := 136373) (z := 5323) s13
  (by decide) (by decide) (by rw [Classical.choose_spec chunk000_data]; decide +kernel) (by rw [Classical.choose_spec chunk000_data]; decide)

private def k1 := chunkStep (rows := Classical.choose chunk001_data) (w := 31947) (x := 1882745) (y := 1884197) (c' := 140836) (z := 5336) k0.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk001_data]; decide +kernel) (by rw [Classical.choose_spec chunk001_data]; decide)

private def k2 := chunkStep (rows := Classical.choose chunk002_data) (w := 45915) (x := 1974576) (y := 1975569) (c' := 147157) (z := 5353) k1.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk002_data]; decide +kernel) (by rw [Classical.choose_spec chunk002_data]; decide)

private def k3 := chunkStep (rows := Classical.choose chunk003_data) (w := 47075) (x := 2068725) (y := 2070192) (c' := 153676) (z := 5370) k2.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk003_data]; decide +kernel) (by rw [Classical.choose_spec chunk003_data]; decide)

private def k4 := chunkStep (rows := Classical.choose chunk004_data) (w := 51059) (x := 2170844) (y := 2172547) (c' := 160690) (z := 5388) k3.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk004_data]; decide +kernel) (by rw [Classical.choose_spec chunk004_data]; decide)

private def k5 := chunkStep (rows := Classical.choose chunk005_data) (w := 51344) (x := 2273532) (y := 2275471) (c' := 167729) (z := 5405) k4.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk005_data]; decide +kernel) (by rw [Classical.choose_spec chunk005_data]; decide)

private def k6 := chunkStep (rows := Classical.choose chunk006_data) (w := 48689) (x := 2370909) (y := 2372378) (c' := 174313) (z := 5421) k5.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk006_data]; decide +kernel) (by rw [Classical.choose_spec chunk006_data]; decide)

private def k7 := chunkStep (rows := Classical.choose chunk007_data) (w := 40926) (x := 2452761) (y := 2453920) (c' := 179873) (z := 5433) k6.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk007_data]; decide +kernel) (by rw [Classical.choose_spec chunk007_data]; decide)

private def k8 := chunkStep (rows := Classical.choose chunk008_data) (w := 40055) (x := 2532872) (y := 2534307) (c' := 185322) (z := 5445) k7.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk008_data]; decide +kernel) (by rw [Classical.choose_spec chunk008_data]; decide)

private def k9 := chunkStep (rows := Classical.choose chunk009_data) (w := 45051) (x := 2622973) (y := 2624343) (c' := 191411) (z := 5458) k8.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk009_data]; decide +kernel) (by rw [Classical.choose_spec chunk009_data]; decide)

private def k10 := chunkStep (rows := Classical.choose chunk010_data) (w := 55181) (x := 2733335) (y := 2734984) (c' := 198889) (z := 5473) k9.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk010_data]; decide +kernel) (by rw [Classical.choose_spec chunk010_data]; decide)

private def k11 := chunkStep (rows := Classical.choose chunk011_data) (w := 55106) (x := 2843547) (y := 2846098) (c' := 206357) (z := 5488) k10.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk011_data]; decide +kernel) (by rw [Classical.choose_spec chunk011_data]; decide)

private def k12 := chunkStep (rows := Classical.choose chunk012_data) (w := 64643) (x := 2972833) (y := 2974382) (c' := 214980) (z := 5504) k11.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk012_data]; decide +kernel) (by rw [Classical.choose_spec chunk012_data]; decide)

private def k13 := chunkStep (rows := Classical.choose chunk013_data) (w := 55104) (x := 3083041) (y := 3084913) (c' := 222357) (z := 5518) k12.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk013_data]; decide +kernel) (by rw [Classical.choose_spec chunk013_data]; decide)

private def k14 := chunkStep (rows := Classical.choose chunk014_data) (w := 61790) (x := 3206622) (y := 3208847) (c' := 230657) (z := 5532) k13.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk014_data]; decide +kernel) (by rw [Classical.choose_spec chunk014_data]; decide)

private def k15 := chunkStep (rows := Classical.choose chunk015_data) (w := 87384) (x := 3381390) (y := 3383945) (c' := 242296) (z := 5552) k14.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk015_data]; decide +kernel) (by rw [Classical.choose_spec chunk015_data]; decide)

private def k16 := chunkStep (rows := Classical.choose chunk016_data) (w := 79589) (x := 3540567) (y := 3542248) (c' := 252794) (z := 5569) k15.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk016_data]; decide +kernel) (by rw [Classical.choose_spec chunk016_data]; decide)

private def k17 := chunkStep (rows := Classical.choose chunk017_data) (w := 55118) (x := 3650803) (y := 3652670) (c' := 260119) (z := 5580) k16.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk017_data]; decide +kernel) (by rw [Classical.choose_spec chunk017_data]; decide)

private def k18 := chunkStep (rows := Classical.choose chunk018_data) (w := 72675) (x := 3796154) (y := 3798449) (c' := 269717) (z := 5595) k17.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk018_data]; decide +kernel) (by rw [Classical.choose_spec chunk018_data]; decide)

private def k19 := chunkStep (rows := Classical.choose chunk019_data) (w := 83292) (x := 3962738) (y := 3965831) (c' := 280735) (z := 5611) k18.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk019_data]; decide +kernel) (by rw [Classical.choose_spec chunk019_data]; decide)

private def k20 := chunkStep (rows := Classical.choose chunk020_data) (w := 84117) (x := 4130971) (y := 4133732) (c' := 291778) (z := 5626) k19.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk020_data]; decide +kernel) (by rw [Classical.choose_spec chunk020_data]; decide)

private def k21 := chunkStep (rows := Classical.choose chunk021_data) (w := 86059) (x := 4303089) (y := 4305518) (c' := 303031) (z := 5641) k20.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk021_data]; decide +kernel) (by rw [Classical.choose_spec chunk021_data]; decide)

private def k22 := chunkStep (rows := Classical.choose chunk022_data) (w := 70662) (x := 4444414) (y := 4447346) (c' := 312296) (z := 5653) k21.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk022_data]; decide +kernel) (by rw [Classical.choose_spec chunk022_data]; decide)

private def k23 := chunkStep (rows := Classical.choose chunk023_data) (w := 93746) (x := 4631906) (y := 4634790) (c' := 324529) (z := 5668) k22.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk023_data]; decide +kernel) (by rw [Classical.choose_spec chunk023_data]; decide)

private def k24 := chunkStep (rows := Classical.choose chunk024_data) (w := 94912) (x := 4821729) (y := 4824592) (c' := 336857) (z := 5683) k23.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk024_data]; decide +kernel) (by rw [Classical.choose_spec chunk024_data]; decide)

private def k25 := chunkStep (rows := Classical.choose chunk025_data) (w := 111080) (x := 5043889) (y := 5048262) (c' := 351340) (z := 5700) k24.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk025_data]; decide +kernel) (by rw [Classical.choose_spec chunk025_data]; decide)

private def k26 := chunkStep (rows := Classical.choose chunk026_data) (w := 124400) (x := 5292689) (y := 5296450) (c' := 367431) (z := 5717) k25.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk026_data]; decide +kernel) (by rw [Classical.choose_spec chunk026_data]; decide)

private def k27 := chunkStep (rows := Classical.choose chunk027_data) (w := 132194) (x := 5557077) (y := 5560171) (c' := 384421) (z := 5735) k26.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk027_data]; decide +kernel) (by rw [Classical.choose_spec chunk027_data]; decide)

private def k28 := chunkStep (rows := Classical.choose chunk028_data) (w := 110751) (x := 5778579) (y := 5781943) (c' := 398630) (z := 5750) k27.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk028_data]; decide +kernel) (by rw [Classical.choose_spec chunk028_data]; decide)

private def k29 := chunkStep (rows := Classical.choose chunk029_data) (w := 105977) (x := 5990533) (y := 5994166) (c' := 412257) (z := 5763) k28.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk029_data]; decide +kernel) (by rw [Classical.choose_spec chunk029_data]; decide)

private def k30 := chunkStep (rows := Classical.choose chunk030_data) (w := 116898) (x := 6224329) (y := 6227389) (c' := 427179) (z := 5777) k29.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk030_data]; decide +kernel) (by rw [Classical.choose_spec chunk030_data]; decide)

private def k31 := chunkStep (rows := Classical.choose chunk031_data) (w := 119565) (x := 6463459) (y := 6466586) (c' := 442432) (z := 5791) k30.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk031_data]; decide +kernel) (by rw [Classical.choose_spec chunk031_data]; decide)

private def k32 := chunkStep (rows := Classical.choose chunk032_data) (w := 115384) (x := 6694227) (y := 6697494) (c' := 457125) (z := 5804) k31.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk032_data]; decide +kernel) (by rw [Classical.choose_spec chunk032_data]; decide)

private def k33 := chunkStep (rows := Classical.choose chunk033_data) (w := 134568) (x := 6963363) (y := 6968823) (c' := 474324) (z := 5819) k32.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk033_data]; decide +kernel) (by rw [Classical.choose_spec chunk033_data]; decide)

private def k34 := chunkStep (rows := Classical.choose chunk034_data) (w := 169696) (x := 7302755) (y := 7307735) (c' := 495832) (z := 5836) k33.2
  (by decide) (by decide) (by rw [Classical.choose_spec chunk034_data]; decide +kernel) (by rw [Classical.choose_spec chunk034_data]; decide)

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H2_R1.H1 :=
  dispatchLower k0.1 k1.1 k2.1 k3.1 k4.1 k5.1 k6.1 k7.1 k8.1 k9.1 k10.1 k11.1 k12.1 k13.1 k14.1 k15.1 k16.1 k17.1 k18.1 k19.1 k20.1 k21.1 k22.1 k23.1 k24.1 k25.1 k26.1 k27.1 k28.1 k29.1 k30.1 k31.1 k32.1 k33.1 k34.1
