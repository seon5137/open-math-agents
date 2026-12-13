import OMAReductions.R_oeis_a219604_R1

/-! For each odd m a prime q < 230 with m - 4q prime is found by a kernel search; primality is a
gcd test against 200!. -/

theorem prime_of_gcd (p m : ℕ) (h1 : 1 < p) (h2 : p < (m + 1) * (m + 1)) (h3 : Nat.gcd p m.factorial = 1) : p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac ≤ m := by
    by_contra hge
    have : (m + 1) * (m + 1) ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p m.factorial := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hq.pos hlt)
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

def P (x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x 40401 &&
  (Nat.beq (Nat.gcd x (Nat.factorial 200)) 1 || Nat.blt x 201 && Nat.beq (Nat.gcd x (Nat.factorial (x - 1))) 1)

theorem Ps (x : ℕ) (h : P x = true) : x.Prime := by
  simp only [P, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3 | ⟨-, h3⟩⟩ := h
  · exact prime_of_gcd x 200 h1 (by omega) h3
  · exact prime_of_gcd x (x - 1) h1 (by rw [Nat.sub_add_cancel h1.le]; nlinarith) h3

def L : List ℕ := (List.range 230).filter P

def ok (n : ℕ) : Bool := Nat.beq n 38 || L.any fun q => Nat.blt (4 * q) (2 * n + 1) && P (2 * n + 1 - 4 * q)

set_option maxHeartbeats 0 in
theorem c : (List.range 19996).all (fun i => ok (i + 5)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a219604_R1.H1 := by
  intro m hm he0 he1 hm2
  obtain ⟨n, rfl⟩ := hm
  have h := List.all_eq_true.1 c (n - 5) (List.mem_range.2 (by omega))
  simp only [ok, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq,
    show n - 5 + 5 = n by omega] at h
  rcases h with h | ⟨q, hq, h1, h2⟩
  · omega
  · exact ⟨_, q, Ps _ h2, Ps _ (List.mem_filter.1 hq).2, by omega⟩
