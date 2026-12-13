import OMAStatements.S_mo_136417
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_136417.main := fun G _ _ => ⟨fun ⟨hnt, hsub⟩ => by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card_iff_nontrivial.2 hnt).ne'
    have := Fact.mk hp
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
    refine ⟨p, hp, ⟨mulEquivOfPrimeCardEq (p := p) ?_ (by simp)⟩⟩
    rw [← hg, ← Nat.card_zpowers, (hsub (Subgroup.zpowers g)).resolve_left fun h => hp.ne_one (by simp_all [Subgroup.zpowers_eq_bot]), Subgroup.card_top],
  fun ⟨p, hp, ⟨e⟩⟩ => by
    have := Fact.mk hp
    have hc : Nat.card G = p := by rw [Nat.card_congr e.toEquiv]; simp
    have : Fact (Nat.card G).Prime := ⟨hc ▸ hp⟩
    exact ⟨Finite.one_lt_card_iff_nontrivial.1 (hc ▸ hp.one_lt), fun H => H.eq_bot_or_eq_top_of_prime_card⟩⟩
