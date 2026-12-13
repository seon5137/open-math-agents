import OMAStatements.S_mo_98766

theorem OMA.solution : type_of% @OMA.S_mo_98766.main := fun p q r s hp hq hr hs h => by
  rcases hp.dvd_mul.1 (dvd_of_mul_right_dvd h) with h1 | h1
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).1 h1
    rw [(Nat.prime_dvd_prime_iff_eq hq hs).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos h)]
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hs).1 h1
    rw [(Nat.prime_dvd_prime_iff_eq hq hr).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [mul_comm r] at h)), mul_comm]
