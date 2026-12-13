import OMAReductions.R_oeis_a046927_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.A046927H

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

def P (x : ℕ) : Bool := Nat.blt 1 x && Nat.blt x 1681 &&
  (Nat.beq (Nat.gcd x (Nat.factorial 40)) 1 || Nat.blt x 41 && Nat.beq (Nat.gcd x (Nat.factorial (x - 1))) 1)

theorem Ps (x : ℕ) (h : P x = true) : x.Prime := by
  simp only [P, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3 | ⟨-, h3⟩⟩ := h
  · exact prime_of_gcd x 40 h1 (by omega) h3
  · exact prime_of_gcd x (x - 1) h1 (by rw [Nat.sub_add_cancel h1.le]; nlinarith) h3

def ok (n : ℕ) : Bool := (List.range 200).any fun q => Nat.blt (2 * q) n && P q && P (n - 2 * q) &&
  (P (n + 2 * (n - 2 * q)) || P (n + 2 * q))

theorem c : (List.range 87).all (fun i => ok (2 * i + 377)) = true := by decide +kernel

end OMA.A046927H

theorem OMA.solution : OMA.R_oeis_a046927_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 ho h
  obtain ⟨k, rfl⟩ := ho
  obtain ⟨q, -, hq⟩ := List.any_eq_true.1
    (List.all_eq_true.1 OMA.A046927H.c (k - 188) (List.mem_range.2 (by omega)))
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, show 2 * (k - 188) + 377 = 2 * k + 1 by omega] at hq
  obtain ⟨⟨⟨hlt, hq1⟩, hp1⟩, h3⟩ := hq
  have := h _ q (OMA.A046927H.Ps _ hp1) (OMA.A046927H.Ps _ hq1) (by omega)
  rcases h3 with h3 | h3
  · exact this.1 (OMA.A046927H.Ps _ h3)
  · exact this.2 (OMA.A046927H.Ps _ h3)
