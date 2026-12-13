import OMAReductions.R_oeis_a072208_R1

namespace OMA.R_oeis_a072208_R1
set_option maxRecDepth 4096 in
section

private def splitBase : ℕ → ℕ
  | 0 => 10
  | h + 1 =>
    let base := splitBase h
    base * base

private theorem splitBase_eq (h : ℕ) : splitBase h = 10 ^ (2 ^ h) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [splitBase, ih, pow_succ (2 : ℕ), Nat.mul_two, pow_add]

private def countEights : ℕ → ℕ → ℕ
  | 0, n => if n == 8 then 1 else 0
  | h + 1, n =>
    if n == 0 then 0 else
      let base := splitBase h
      countEights h (n % base) + countEights h (n / base)

private theorem countEights_eq (h n : ℕ) (hn : n < 10 ^ (2 ^ h)) :
    countEights h n = (Nat.digits 10 n).count 8 := by
  induction h generalizing n with
  | zero =>
    have hn' : n < 10 := by simpa using hn
    interval_cases n <;> decide
  | succ h ih =>
    by_cases hz : n = 0
    · simp [hz, countEights]
    have hpow : 10 ^ (2 ^ (h + 1)) = 10 ^ (2 ^ h) * 10 ^ (2 ^ h) := by
      rw [pow_succ, Nat.mul_two, pow_add]
    have hm : n % 10 ^ (2 ^ h) < 10 ^ (2 ^ h) := Nat.mod_lt _ (by positivity)
    have hd : n / 10 ^ (2 ^ h) < 10 ^ (2 ^ h) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).2 (hpow ▸ hn)
    simpa only [countEights, beq_iff_eq, hz, if_false, splitBase_eq, ih _ hm, ih _ hd] using
      (count_eights_split n (2 ^ h)).symm

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => !(countEights 10 (Nat.factorial (start + len)) == 54) && checkRange start len

private theorem checkRange_sound (start len k : ℕ) (hk : start ≤ k)
    (hlt : k < start + len) (hcheck : checkRange start len = true) :
    countEights 10 (Nat.factorial k) ≠ 54 := by
  induction len with
  | zero => omega
  | succ len ih =>
    have ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases heq : k = start + len
    · simpa [heq] using hhead
    · exact ih (by omega) htail

private theorem factorialBound : Nat.factorial 399 < splitBase 10 :=
  Nat.le_of_ble_eq_true (by rfl)

set_option maxHeartbeats 0 in
private theorem qa (j : ℕ) (h : j < 10) : checkRange (j * 20) 20 = true := by
  interval_cases j <;> rfl
set_option maxHeartbeats 0 in
private theorem qb (j : ℕ) (h1 : 10 ≤ j) (h2 : j < 20) : checkRange (j * 20) 20 = true := by
  interval_cases j <;> rfl

private theorem allBlocksChecked (b : ℕ) (hb : b < 20) :
    checkRange (b * 20) 20 = true := by
  rcases Nat.lt_or_ge b 10 with h1 | h1
  · exact qa _ h1
  exact qb _ h1 (by omega)

end

end OMA.R_oeis_a072208_R1

open OMA.R_oeis_a072208_R1

-- Step H1 of reduction oeis-a072208.R1 (reductions/oeis-a072208.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_oeis_a072208_R1.H1 := by
  intro k hk
  have hbound : Nat.factorial k < 10 ^ (2 ^ 10 : ℕ) := by
    rw [← splitBase_eq]
    exact (Nat.factorial_le (by omega : k ≤ 399)).trans_lt factorialBound
  rw [← countEights_eq 10 _ hbound]
  exact checkRange_sound (k / 20 * 20) 20 k (by omega) (by omega)
    (allBlocksChecked (k / 20) (by omega))
