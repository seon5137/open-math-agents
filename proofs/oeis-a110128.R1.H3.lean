import OMAReductions.R_oeis_a110128_R1
import Mathlib

-- Step oeis-a110128.R1.H3: hypothesis H3 of reduction oeis-a110128.R1
-- Credit: @ToshikiShimizu
-- H3 := ∀ n : ℕ, 1 ≤ n → n ≤ 9 → (∑ j ∈ Finset.range 25, coefficient j n * (a (n + j) : ℤ)) = 0

namespace OMA.P_oeis_a110128_R1_H3

open OMA.S_oeis_a110128
open OMA.R_oeis_a110128_R1

/-! ### Part 1: 1D adjacent-edge contraction on `Equiv.Perm (Fin M)` -/

private def insertAt {m : ℕ} (j : Fin (m + 1)) (y : Fin m) : Fin (m + 1) :=
  if y.val < j.val then ⟨y.val, by omega⟩ else ⟨y.val + 1, by omega⟩

private def removeAt {m : ℕ} (j x : Fin (m + 1)) (hx : x ≠ j) : Fin m :=
  if h : x.val < j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

private lemma insertAt_ne {m : ℕ} (j : Fin (m + 1)) (y : Fin m) : insertAt j y ≠ j := by
  unfold insertAt
  split_ifs <;> simp [Fin.ext_iff] <;> omega

private lemma removeAt_insertAt {m : ℕ} (j : Fin (m + 1)) (y : Fin m) :
    removeAt j (insertAt j y) (insertAt_ne j y) = y := by
  by_cases hy : y.val < j.val
  · simp [insertAt, removeAt, hy, Fin.ext_iff]
  · simp [insertAt, removeAt, hy, show ¬ y.val + 1 < j.val by omega, Fin.ext_iff]

private lemma insertAt_removeAt {m : ℕ} (j x : Fin (m + 1)) (hx : x ≠ j) :
    insertAt j (removeAt j x hx) = x := by
  unfold insertAt removeAt
  have hne : x.val ≠ j.val := fun h => hx (Fin.ext h)
  split_ifs <;> simp [Fin.ext_iff] at * <;> omega

private def insertPerm {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x = i then j else insertAt j (g (removeAt i x hx))
  invFun y := if hy : y = j then i else insertAt i (g.symm (removeAt j y hy))
  left_inv x := by
    by_cases hx : x = i
    · subst hx; simp
    · simp only [hx, ↓reduceDIte, insertAt_ne, removeAt_insertAt, Equiv.symm_apply_apply,
        insertAt_removeAt]
  right_inv y := by
    by_cases hy : y = j
    · subst hy; simp
    · simp only [hy, ↓reduceDIte, insertAt_ne, removeAt_insertAt, Equiv.apply_symm_apply,
        insertAt_removeAt]

private lemma insertPerm_apply_self {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    insertPerm i j g i = j := by
  simp [insertPerm]

private lemma insertPerm_apply_ne {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m))
    {x : Fin (m + 1)} (hx : x ≠ i) :
    insertPerm i j g x = insertAt j (g (removeAt i x hx)) := by
  simp [insertPerm, hx]

private def deletePerm {m : ℕ} (i : Fin (m + 1)) (f : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin m) where
  toFun x := removeAt (f i) (f (insertAt i x)) (fun h => insertAt_ne i x (f.injective h))
  invFun y := removeAt i (f.symm (insertAt (f i) y))
    (fun h => insertAt_ne (f i) y (by have := congrArg f h; rw [Equiv.apply_symm_apply] at this; exact this))
  left_inv x := by
    simp only [insertAt_removeAt, Equiv.symm_apply_apply, removeAt_insertAt]
  right_inv y := by
    simp only [insertAt_removeAt, Equiv.apply_symm_apply, removeAt_insertAt]

private lemma deletePerm_insertPerm {m : ℕ} (i j : Fin (m + 1)) (g : Equiv.Perm (Fin m)) :
    deletePerm i (insertPerm i j g) = g := by
  ext x
  simp only [deletePerm, Equiv.coe_fn_mk, insertPerm_apply_self,
    insertPerm_apply_ne i j g (insertAt_ne i x), removeAt_insertAt]

private lemma insertPerm_deletePerm {m : ℕ} (i : Fin (m + 1)) (f : Equiv.Perm (Fin (m + 1))) :
    insertPerm i (f i) (deletePerm i f) = f := by
  apply Equiv.ext; intro x
  by_cases hx : x = i
  · subst hx; simp [insertPerm_apply_self]
  · rw [insertPerm_apply_ne i (f i) (deletePerm i f) hx]
    dsimp [deletePerm]
    rw [insertAt_removeAt, insertAt_removeAt]

private def Valid1D (M : ℕ) (E : Finset ℕ) (f : Equiv.Perm (Fin M)) : Prop :=
  ∀ e ∈ E, ∀ h : e + 1 < M, Nat.dist (f ⟨e, by omega⟩).val (f ⟨e + 1, h⟩).val = 1

private instance (M : ℕ) (E : Finset ℕ) (f : Equiv.Perm (Fin M)) : Decidable (Valid1D M E f) :=
  inferInstanceAs (Decidable (∀ e ∈ E, ∀ h : e + 1 < M,
    Nat.dist (f ⟨e, by omega⟩).val (f ⟨e + 1, h⟩).val = 1))

private def runs (E : Finset ℕ) : ℕ :=
  (E.filter (fun e => e = 0 ∨ e - 1 ∉ E)).card

private lemma nat_dist_eq_one_iff (a b : ℕ) : Nat.dist a b = 1 ↔ (a + 1 = b ∨ b + 1 = a) := by
  unfold Nat.dist
  omega

private lemma removeAt_dist_one {m : ℕ} (j x y : Fin (m + 1)) (hx : x ≠ j) (hy : y ≠ j)
    (hd : Nat.dist x.val y.val = 1) :
    Nat.dist (removeAt j x hx).val (removeAt j y hy).val = 1 := by
  unfold removeAt
  have hnx : x.val ≠ j.val := fun h => hx (Fin.ext h)
  have hny : y.val ≠ j.val := fun h => hy (Fin.ext h)
  rw [nat_dist_eq_one_iff] at hd ⊢
  split_ifs <;> simp <;> omega

private lemma insertAt_dist_one_of_ne {m : ℕ} (j : Fin (m + 1)) (x y : Fin m)
    (hd : Nat.dist x.val y.val = 1)
    (hnsplit : ¬ ((x.val + 1 = j.val ∧ y.val = j.val) ∨ (y.val + 1 = j.val ∧ x.val = j.val))) :
    Nat.dist (insertAt j x).val (insertAt j y).val = 1 := by
  unfold insertAt
  rw [nat_dist_eq_one_iff] at hd ⊢
  split_ifs <;> simp <;> omega

private lemma runs_erase_max {E : Finset ℕ} (hne : E.Nonempty) :
    let e := E.max' hne
    runs E = runs (E.erase e) + if (e = 0 ∨ e - 1 ∉ E) then 1 else 0 := by
  intro e
  have he : e ∈ E := Finset.max'_mem E hne
  have hmax : ∀ x ∈ E, x ≤ e := fun x hx => Finset.le_max' E x hx
  have hfilt : (E.erase e).filter (fun x => x = 0 ∨ x - 1 ∉ E.erase e) =
      (E.filter (fun x => x = 0 ∨ x - 1 ∉ E)).erase e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne_x, hxE⟩, hcond⟩
      refine ⟨hne_x, hxE, ?_⟩
      rcases hcond with rfl | hnot
      · left; rfl
      · right; intro hmem
        apply hnot
        have hne1 : x - 1 ≠ e := by have := hmax x hxE; omega
        exact ⟨hne1, hmem⟩
    · rintro ⟨hne_x, hxE, hcond⟩
      refine ⟨⟨hne_x, hxE⟩, ?_⟩
      rcases hcond with rfl | hnot
      · left; rfl
      · right; rintro ⟨_, hmem⟩
        exact hnot hmem
  unfold runs
  rw [hfilt]
  split_ifs with hcond
  · have hmem : e ∈ E.filter (fun x => x = 0 ∨ x - 1 ∉ E) := Finset.mem_filter.mpr ⟨he, hcond⟩
    have := Finset.card_erase_add_one hmem
    omega
  · have hnot : e ∉ E.filter (fun x => x = 0 ∨ x - 1 ∉ E) := by
      simp only [Finset.mem_filter, he, true_and]; exact hcond
    rw [Finset.erase_eq_of_notMem hnot, add_zero]

private lemma card_valid1D :
    ∀ (k M : ℕ) (E : Finset ℕ), E.card = k → (∀ e ∈ E, e + 1 < M) →
    (Finset.univ.filter (Valid1D M E)).card = 2 ^ runs E * (M - E.card).factorial
  | 0, M, E, hcard, _ => by
    have hE : E = ∅ := Finset.card_eq_zero.mp hcard
    subst hE
    have hf : Finset.univ.filter (Valid1D M ∅) = (Finset.univ : Finset (Equiv.Perm (Fin M))) := by
      ext f; simp [Valid1D]
    rw [hf, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp [runs]
  | k + 1, M, E, hcard, hbound => by
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    set e := E.max' hne with he_def
    have heE : e ∈ E := Finset.max'_mem E hne
    have hmax : ∀ x ∈ E, x ≤ e := fun x hx => Finset.le_max' E x hx
    have hltM : e + 1 < M := hbound e heE
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    let E' := E.erase e
    have hE'card : E'.card = k := by
      have := Finset.card_erase_of_mem heE
      dsimp only [E']
      omega
    have hE'bound : ∀ x ∈ E', x + 1 < m := by
      intro x hx
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hne_x : x ≠ e := (Finset.mem_erase.mp hx).1
      have := hmax x hxE
      omega
    have ih := card_valid1D k m E' hE'card hE'bound
    let i : Fin (m + 1) := ⟨e + 1, hltM⟩
    have hdelete_valid : ∀ f : Equiv.Perm (Fin (m + 1)),
        Valid1D (m + 1) E f → Valid1D m E' (deletePerm i f) := by
      intro f hf x hx hxm
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hne_x : x ≠ e := (Finset.mem_erase.mp hx).1
      have hle_e : x ≤ e := hmax x hxE
      have h1 : insertAt i ⟨x, by omega⟩ = ⟨x, by omega⟩ := by
        unfold insertAt; simp [i, show x < e + 1 by omega]
      have h2 : insertAt i ⟨x + 1, hxm⟩ = ⟨x + 1, by omega⟩ := by
        unfold insertAt; simp [i, show x + 1 < e + 1 by omega]
      have hd := hf x hxE (by omega)
      simp only [deletePerm, Equiv.coe_fn_mk, h1, h2]
      exact removeAt_dist_one (f i) (f ⟨x, by omega⟩) (f ⟨x + 1, by omega⟩) _ _ hd
    have hruns := runs_erase_max hne
    dsimp only at hruns
    rw [← he_def] at hruns
    by_cases hiso : e = 0 ∨ e - 1 ∉ E
    · -- Case A: e is an isolated edge -> 2-to-1 bijection with Bool × Valid1D m E'
      rw [if_pos hiso] at hruns
      let S_hi := Finset.univ.filter (Valid1D (m + 1) E)
      let S_lo := (Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter (Valid1D m E'))
      have hbij : S_hi.card = S_lo.card := by
        apply Finset.card_bij
          (fun f hf => (decide ((f ⟨e, by omega⟩).val < (f i).val), deletePerm i f))
        · intro f hf
          simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product] at hf ⊢
          exact hdelete_valid f hf
        · intro f1 hf1 f2 hf2 heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hb, hdel⟩ := heq
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
          have hd1 : Nat.dist (f1 ⟨e, by omega⟩).val (f1 i).val = 1 := hf1 e heE hltM
          have hd2 : Nat.dist (f2 ⟨e, by omega⟩).val (f2 i).val = 1 := hf2 e heE hltM
          have hfe1 : insertAt i ⟨e, by omega⟩ = ⟨e, by omega⟩ := by
            unfold insertAt; simp [i]
          have hfi_eq : f1 i = f2 i := by
            have hge : deletePerm i f1 ⟨e, by omega⟩ = deletePerm i f2 ⟨e, by omega⟩ :=
              congrArg (fun g => g ⟨e, by omega⟩) hdel
            simp only [deletePerm, Equiv.coe_fn_mk, hfe1, removeAt] at hge
            rw [nat_dist_eq_one_iff] at hd1 hd2
            ext
            by_cases h1 : (f1 ⟨e, by omega⟩).val < (f1 i).val
            · have h2 : (f2 ⟨e, by omega⟩).val < (f2 i).val := by
                have := of_decide_eq_true (hb ▸ decide_eq_true h1); exact this
              simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hge
              omega
            · have h2 : ¬ (f2 ⟨e, by omega⟩).val < (f2 i).val := by
                intro h2
                have := of_decide_eq_true (hb.symm ▸ decide_eq_true h2)
                exact h1 this
              simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hge
              omega
          rw [← insertPerm_deletePerm i f1, ← insertPerm_deletePerm i f2, hfi_eq, hdel]
        · rintro ⟨b, g⟩ hbg
          simp only [S_lo, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hbg
          let ge := g ⟨e, by omega⟩
          let j : Fin (m + 1) := if b then ⟨ge.val + 1, by omega⟩ else ⟨ge.val, by omega⟩
          let f := insertPerm i j g
          refine ⟨f, ?_, ?_⟩
          · simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
            intro x hx hxlt
            by_cases hxe : x = e
            · subst hxe
              have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
              have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
                unfold removeAt; simp [i]
              change Nat.dist (f ⟨e, by omega⟩).val (f i).val = 1
              rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
              unfold insertAt
              cases b <;> simp [j, ge, nat_dist_eq_one_iff]
            · have hxE' : x ∈ E' := Finset.mem_erase.mpr ⟨hxe, hx⟩
              have hlt_e : x + 1 < e := by
                have hle := hmax x hx
                rcases hiso with he0 | hnot
                · omega
                · have hne1 : x ≠ e - 1 := fun h => hnot (h ▸ hx)
                  omega
              have hne1 : (⟨x, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
              have hne2 : (⟨x + 1, hxlt⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
              have hr1 : removeAt i ⟨x, by omega⟩ hne1 = ⟨x, by omega⟩ := by
                unfold removeAt; simp [i, show x < e + 1 by omega]
              have hr2 : removeAt i ⟨x + 1, hxlt⟩ hne2 = ⟨x + 1, by omega⟩ := by
                unfold removeAt; simp [i, show x + 1 < e + 1 by omega]
              rw [insertPerm_apply_ne i j g hne1, insertPerm_apply_ne i j g hne2, hr1, hr2]
              have hgx : g ⟨x, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have hgx1 : g ⟨x + 1, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              apply insertAt_dist_one_of_ne j _ _ (hbg x hxE' (by omega))
              have h1 : (g ⟨x, by omega⟩).val ≠ ge.val := fun h => hgx (Fin.ext h)
              have h2 : (g ⟨x + 1, by omega⟩).val ≠ ge.val := fun h => hgx1 (Fin.ext h)
              cases b <;> simp [j] <;> omega
          · ext1
            · have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
              have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
                unfold removeAt; simp [i]
              dsimp only
              rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
              unfold insertAt
              cases b <;> simp [j, ge]
            · exact deletePerm_insertPerm i j g
      change S_hi.card = _
      rw [hbij]
      simp only [S_lo, Finset.card_product, Finset.card_univ, Fintype.card_bool, ih]
      rw [hruns, pow_succ', show m + 1 - E.card = m - E'.card by omega]
      ring
    · -- Case B: 0 < e ∧ e - 1 ∈ E -> 1-to-1 bijection with Valid1D m E'
      rw [if_neg hiso, add_zero] at hruns
      push Not at hiso
      obtain ⟨he0, hem1E⟩ := hiso
      have hem1E' : e - 1 ∈ E' := Finset.mem_erase.mpr ⟨by omega, hem1E⟩
      let S_hi := Finset.univ.filter (Valid1D (m + 1) E)
      let S_lo := Finset.univ.filter (Valid1D m E')
      have hbij : S_hi.card = S_lo.card := by
        apply Finset.card_bij (fun f _ => deletePerm i f)
        · intro f hf
          simp only [S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact hdelete_valid f hf
        · intro f1 hf1 f2 hf2 hdel
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
          have hfe_ins : insertAt i ⟨e, by omega⟩ = ⟨e, by omega⟩ := by unfold insertAt; simp [i]
          have hfem1_ins : insertAt i ⟨e - 1, by omega⟩ = ⟨e - 1, by omega⟩ := by
            unfold insertAt; simp [i, show e - 1 < e + 1 by omega]
          have hd_e1 : Nat.dist (f1 ⟨e, by omega⟩).val (f1 i).val = 1 := hf1 e heE hltM
          have hd_e2 : Nat.dist (f2 ⟨e, by omega⟩).val (f2 i).val = 1 := hf2 e heE hltM
          have hd_m1 := hf1 (e - 1) hem1E (by omega)
          have hd_m2 := hf2 (e - 1) hem1E (by omega)
          have hne_1 : f1 ⟨e - 1, by omega⟩ ≠ f1 i := fun h => by
            have := congrArg Fin.val (f1.injective h); simp [i] at this
          have hne_2 : f2 ⟨e - 1, by omega⟩ ≠ f2 i := fun h => by
            have := congrArg Fin.val (f2.injective h); simp [i] at this
          have hge : deletePerm i f1 ⟨e, by omega⟩ = deletePerm i f2 ⟨e, by omega⟩ :=
            congrArg (fun g => g ⟨e, by omega⟩) hdel
          have hgm : deletePerm i f1 ⟨e - 1, by omega⟩ = deletePerm i f2 ⟨e - 1, by omega⟩ :=
            congrArg (fun g => g ⟨e - 1, by omega⟩) hdel
          simp only [deletePerm, Equiv.coe_fn_mk, hfe_ins, hfem1_ins, removeAt] at hge hgm
          rw [nat_dist_eq_one_iff] at hd_e1 hd_e2 hd_m1 hd_m2
          have hfi_eq : f1 i = f2 i := by
            have hne1v : (f1 ⟨e - 1, by omega⟩).val ≠ (f1 i).val := fun h => hne_1 (Fin.ext h)
            have hne2v : (f2 ⟨e - 1, by omega⟩).val ≠ (f2 i).val := fun h => hne_2 (Fin.ext h)
            have hidx : e - 1 + 1 = e := by omega
            have hm1' : (f1 ⟨e - 1, by omega⟩).val + 1 = (f1 ⟨e, by omega⟩).val ∨
                (f1 ⟨e, by omega⟩).val + 1 = (f1 ⟨e - 1, by omega⟩).val := by
              simpa [hidx] using hd_m1
            have hm2' : (f2 ⟨e - 1, by omega⟩).val + 1 = (f2 ⟨e, by omega⟩).val ∨
                (f2 ⟨e, by omega⟩).val + 1 = (f2 ⟨e - 1, by omega⟩).val := by
              simpa [hidx] using hd_m2
            ext
            split_ifs at hge hgm <;> simp only [Fin.mk.injEq] at hge hgm <;> omega
          rw [← insertPerm_deletePerm i f1, ← insertPerm_deletePerm i f2, hfi_eq, hdel]
        · intro g hg
          simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          let ge := g ⟨e, by omega⟩
          let gm := g ⟨e - 1, by omega⟩
          let j : Fin (m + 1) := if gm.val < ge.val then ⟨ge.val + 1, by omega⟩ else ⟨ge.val, by omega⟩
          let f := insertPerm i j g
          refine ⟨f, ?_, deletePerm_insertPerm i j g⟩
          simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdm : Nat.dist gm.val ge.val = 1 := by
            have := hg (e - 1) hem1E' (by omega)
            simpa [gm, ge, show e - 1 + 1 = e by omega] using this
          rw [nat_dist_eq_one_iff] at hdm
          intro x hx hxlt
          by_cases hxe : x = e
          · subst hxe
            have hne_e : (⟨e, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
            have hrem : removeAt i ⟨e, by omega⟩ hne_e = ⟨e, by omega⟩ := by
              unfold removeAt; simp [i]
            change Nat.dist (f ⟨e, by omega⟩).val (f i).val = 1
            rw [insertPerm_apply_self, insertPerm_apply_ne i j g hne_e, hrem]
            by_cases hlt : gm.val < ge.val <;>
              simp [j, ge, hlt, insertAt, nat_dist_eq_one_iff] <;> omega
          · have hxE' : x ∈ E' := Finset.mem_erase.mpr ⟨hxe, hx⟩
            have hle_e : x ≤ e - 1 := by have := hmax x hx; omega
            have hne1 : (⟨x, by omega⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
            have hne2 : (⟨x + 1, hxlt⟩ : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]; omega
            have hr1 : removeAt i ⟨x, by omega⟩ hne1 = ⟨x, by omega⟩ := by
              unfold removeAt; simp [i, show x < e + 1 by omega]
            have hr2 : removeAt i ⟨x + 1, hxlt⟩ hne2 = ⟨x + 1, by omega⟩ := by
              unfold removeAt; simp [i, show x + 1 < e + 1 by omega]
            rw [insertPerm_apply_ne i j g hne1, insertPerm_apply_ne i j g hne2, hr1, hr2]
            apply insertAt_dist_one_of_ne j _ _ (hg x hxE' (by omega))
            by_cases hxm : x = e - 1
            · subst hxm
              have h1 : g ⟨e - 1, by omega⟩ = gm := rfl
              have h2 : g ⟨e - 1 + 1, by omega⟩ = ge := by
                congr 1; ext; dsimp only; omega
              rw [h1, h2]
              dsimp only [j]
              split_ifs <;> simp <;> omega
            · have hlt_m : x + 1 < e := by omega
              have hgx : g ⟨x, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have hgx1 : g ⟨x + 1, by omega⟩ ≠ ge := fun h => by
                have := congrArg Fin.val (g.injective h); simp at this; omega
              have h1 : (g ⟨x, by omega⟩).val ≠ ge.val := fun h => hgx (Fin.ext h)
              have h2 : (g ⟨x + 1, by omega⟩).val ≠ ge.val := fun h => hgx1 (Fin.ext h)
              dsimp only [j]
              split_ifs <;> simp <;> omega
      change S_hi.card = _
      rw [hbij, ih, hruns, show m + 1 - E.card = m - E'.card by omega]

/-! ### Part 2: Inclusion-exclusion and even/odd path decomposition -/

private def Violates {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Fin (n - 2)) : Prop :=
  Nat.dist (p ⟨e.val, by omega⟩).val (p ⟨e.val + 2, by omega⟩).val = 2

private instance {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Fin (n - 2)) :
    Decidable (Violates p e) :=
  inferInstanceAs (Decidable (Nat.dist (p ⟨e.val, by omega⟩).val (p ⟨e.val + 2, by omega⟩).val = 2))

private lemma admissible_iff_not_violates {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Admissible p ↔ ∀ e : Fin (n - 2), ¬ Violates p e := by
  unfold Admissible Violates
  constructor
  · intro h e
    exact h ⟨e.val, by omega⟩ ⟨e.val + 2, by omega⟩ rfl
  · intro h i j hij
    have hi : i.val < n - 2 := by omega
    have hj : j = ⟨i.val + 2, by omega⟩ := Fin.ext hij
    rw [hj]
    exact h ⟨i.val, hi⟩

private lemma a_eq_ie (n : ℕ) :
    (a n : ℤ) = ∑ S : Finset (Fin (n - 2)),
      (-1 : ℤ) ^ S.card * ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) := by
  have h1 : ∀ S : Finset (Fin (n - 2)),
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) =
        ∑ p : Equiv.Perm (Fin n), if (∀ e ∈ S, Violates p e) then (1 : ℤ) else 0 := by
    intro S
    simp [Finset.sum_boole]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold a
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  let B : Finset (Fin (n - 2)) := Finset.univ.filter (fun e => Violates p e)
  have hsub : ∀ S : Finset (Fin (n - 2)), (∀ e ∈ S, Violates p e) ↔ S ∈ B.powerset := by
    intro S
    simp [B, Finset.mem_powerset, Finset.subset_iff]
  simp_rw [hsub, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun S : Finset (Fin (n - 2)) => S ∈ B.powerset)) = B.powerset := by
    ext S; simp
  rw [hfilt]
  have hpow : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = if B = ∅ then 1 else 0 := by
    by_cases hB : B = ∅
    · rw [hB]; simp
    · rw [if_neg hB]
      have hsum : ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = ((-1 : ℤ) + 1) ^ B.card := by
        rw [add_pow, Finset.sum_powerset_apply_card (f := fun k => (-1 : ℤ) ^ k)]
        apply Finset.sum_congr rfl
        intro k _
        simp [mul_comm]
      rw [hsum]
      simp [Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hB)]
  rw [hpow]
  have hBemp : B = ∅ ↔ ∀ e : Fin (n - 2), ¬ Violates p e := by
    simp [B, Finset.eq_empty_iff_forall_notMem]
  by_cases h : Admissible p
  · have h' := (admissible_iff_not_violates p).mp h
    simp [h, hBemp.mpr h']
  · have h' : ¬ ∀ e : Fin (n - 2), ¬ Violates p e := mt (admissible_iff_not_violates p).mpr h
    simp [h, mt hBemp.mp h']

private def Le (n : ℕ) : ℕ := (n + 1) / 2
private def Lo (n : ℕ) : ℕ := n / 2

private abbrev PathCfg (L : ℕ) : Type :=
  { sc : Finset (Fin (L - 1)) × (Fin L → Bool) //
    ∀ e ∈ sc.1, sc.2 ⟨e.val, by omega⟩ = sc.2 ⟨e.val + 1, by omega⟩ }

private instance (L : ℕ) : Fintype (PathCfg L) :=
  inferInstanceAs (Fintype { sc : Finset (Fin (L - 1)) × (Fin L → Bool) //
    ∀ e ∈ sc.1, sc.2 ⟨e.val, by omega⟩ = sc.2 ⟨e.val + 1, by omega⟩ })

private def cfgVe {L : ℕ} (sc : PathCfg L) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => !sc.1.2 i)).card

private def cfgEdges {L : ℕ} (sc : PathCfg L) (b : Bool) : Finset (Fin (L - 1)) :=
  sc.1.1.filter (fun e => sc.1.2 ⟨e.val, by omega⟩ == b)

private def cfgKe {L : ℕ} (sc : PathCfg L) : ℕ := (cfgEdges sc false).card
private def cfgKo {L : ℕ} (sc : PathCfg L) : ℕ := (cfgEdges sc true).card

private def cfgRuns {L : ℕ} (sc : PathCfg L) (b : Bool) : ℕ :=
  ((cfgEdges sc b).filter (fun e => e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1)).card

private def cfgWeight {L : ℕ} (sc : PathCfg L) : ℤ :=
  (-1 : ℤ) ^ sc.1.1.card * (2 : ℤ) ^ (cfgRuns sc false + cfgRuns sc true)

/-- Compress the indices of `Fin L` where `c i = b` into `Fin M`, and map `cfgEdges sc b` to adjacent edges on `Fin M`. -/
private def compressIdx {L : ℕ} (c : Fin L → Bool) (b : Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => j.val < i.val ∧ c j = b)).card

private lemma compressIdx_lt {L : ℕ} (c : Fin L → Bool) (b : Bool) (i : Fin L) (hi : c i = b) :
    compressIdx c b i < (Finset.univ.filter (fun j : Fin L => c j = b)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [hi], by simp⟩
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2

private lemma compressIdx_strictMono {L : ℕ} (c : Fin L → Bool) (b : Bool)
    {i1 i2 : Fin L} (h1 : c i1 = b) (hlt : i1.val < i2.val) :
    compressIdx c b i1 < compressIdx c b i2 := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, h1⟩
    · simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨by omega, hj.2⟩

private lemma compressIdx_succ {L : ℕ} (c : Fin L → Bool) (b : Bool)
    (e : ℕ) (he : e + 1 < L) (h0 : c ⟨e, by omega⟩ = b) :
    compressIdx c b ⟨e + 1, he⟩ = compressIdx c b ⟨e, by omega⟩ + 1 := by
  unfold compressIdx
  have hset : Finset.univ.filter (fun j : Fin L => j.val < e + 1 ∧ c j = b) =
      insert ⟨e, by omega⟩ (Finset.univ.filter (fun j : Fin L => j.val < e ∧ c j = b)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hlt, hcb⟩
      by_cases hje : j.val = e
      · left; exact hje
      · right; exact ⟨by omega, hcb⟩
    · rintro (rfl | ⟨hlt, hcb⟩)
      · exact ⟨by omega, h0⟩
      · exact ⟨by omega, hcb⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

private def compressEdges {L : ℕ} (sc : PathCfg L) (b : Bool) : Finset ℕ :=
  (cfgEdges sc b).image (fun e => compressIdx sc.1.2 b ⟨e.val, by omega⟩)

private lemma compressEdges_card {L : ℕ} (sc : PathCfg L) (b : Bool) :
    (compressEdges sc b).card = (cfgEdges sc b).card := by
  unfold compressEdges
  apply Finset.card_image_of_injOn
  intro e1 he1 e2 he2 heq
  simp only [Finset.mem_coe, cfgEdges, Finset.mem_filter, beq_iff_eq] at he1 he2
  rcases lt_trichotomy e1.val e2.val with hlt | hval | hgt
  · have := compressIdx_strictMono sc.1.2 b he1.2 (i2 := ⟨e2.val, by omega⟩) hlt
    dsimp only at heq; omega
  · exact Fin.ext hval
  · have := compressIdx_strictMono sc.1.2 b he2.2 (i2 := ⟨e1.val, by omega⟩) hgt
    dsimp only at heq; omega

private lemma compressEdges_bound {L : ℕ} (sc : PathCfg L) (b : Bool) :
    ∀ x ∈ compressEdges sc b, x + 1 < (Finset.univ.filter (fun j : Fin L => sc.1.2 j = b)).card := by
  intro x hx
  unfold compressEdges at hx
  rw [Finset.mem_image] at hx
  obtain ⟨e, he, rfl⟩ := hx
  simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he
  have h1 : sc.1.2 ⟨e.val + 1, by omega⟩ = b := by rw [← sc.2 e he.1]; exact he.2
  rw [← compressIdx_succ sc.1.2 b e.val (by omega) he.2]
  exact compressIdx_lt sc.1.2 b ⟨e.val + 1, by omega⟩ h1

private lemma compressEdges_runs {L : ℕ} (sc : PathCfg L) (b : Bool) :
    runs (compressEdges sc b) = cfgRuns sc b := by
  unfold runs cfgRuns compressEdges
  let f : Fin (L - 1) → ℕ := fun e => compressIdx sc.1.2 b ⟨e.val, by omega⟩
  have hinj : Set.InjOn f (cfgEdges sc b) := by
    intro e1 he1 e2 he2 heq
    simp only [Finset.mem_coe, cfgEdges, Finset.mem_filter, beq_iff_eq] at he1 he2
    rcases lt_trichotomy e1.val e2.val with hlt | hval | hgt
    · have := compressIdx_strictMono sc.1.2 b he1.2 (i2 := ⟨e2.val, by omega⟩) hlt
      change compressIdx sc.1.2 b ⟨e1.val, by omega⟩ = compressIdx sc.1.2 b ⟨e2.val, by omega⟩ at heq
      omega
    · exact Fin.ext hval
    · have := compressIdx_strictMono sc.1.2 b he2.2 (i2 := ⟨e1.val, by omega⟩) hgt
      change compressIdx sc.1.2 b ⟨e1.val, by omega⟩ = compressIdx sc.1.2 b ⟨e2.val, by omega⟩ at heq
      omega
  have hiff : ∀ e ∈ cfgEdges sc b,
      (f e = 0 ∨ f e - 1 ∉ (cfgEdges sc b).image f) ↔
      (e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1) := by
    intro e he
    simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he
    constructor
    · intro h
      by_cases he0 : e.val = 0
      · exact Or.inl he0
      · right
        intro hlt hm
        rcases h with hf0 | hnot
        · have hm_b : sc.1.2 ⟨e.val - 1, by omega⟩ = b := by
            have := sc.2 ⟨e.val - 1, hlt⟩ hm
            have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at this
            rw [this]; exact he.2
          have hpos := compressIdx_strictMono sc.1.2 b hm_b (i2 := ⟨e.val, by omega⟩) (by dsimp only; omega)
          change compressIdx sc.1.2 b ⟨e.val, by omega⟩ = 0 at hf0
          omega
        · apply hnot
          rw [Finset.mem_image]
          have hm_b : sc.1.2 ⟨e.val - 1, by omega⟩ = b := by
            have := sc.2 ⟨e.val - 1, hlt⟩ hm
            have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
              ext; dsimp only; omega
            rw [hidx] at this
            rw [this]; exact he.2
          refine ⟨⟨e.val - 1, hlt⟩, Finset.mem_filter.mpr ⟨hm, by simp [hm_b]⟩, ?_⟩
          have hsucc := compressIdx_succ sc.1.2 b (e.val - 1) (by omega) hm_b
          have hidx : (⟨e.val - 1 + 1, by omega⟩ : Fin L) = ⟨e.val, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at hsucc
          change compressIdx sc.1.2 b ⟨e.val - 1, by omega⟩ = compressIdx sc.1.2 b ⟨e.val, by omega⟩ - 1
          omega
    · intro h
      by_cases hf0 : f e = 0
      · exact Or.inl hf0
      · right
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨e', he', heq⟩ := hmem
        simp only [cfgEdges, Finset.mem_filter, beq_iff_eq] at he'
        have hlt : e'.val < e.val := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with heqv | hgt
          · have : e' = e := Fin.ext heqv.symm
            rw [this] at heq
            omega
          · have := compressIdx_strictMono sc.1.2 b he.2 (i2 := ⟨e'.val, by omega⟩) hgt
            change f e < f e' at this
            omega
        rcases h with he0 | hnot
        · omega
        · by_cases hstep : e'.val = e.val - 1
          · have he'eq : (⟨e.val - 1, by omega⟩ : Fin (L - 1)) = e' := Fin.ext (by dsimp only; omega)
            exact hnot (by omega) (he'eq ▸ he'.1)
          · -- e'.val + 1 < e.val, and both e'.val and e'.val + 1 have color b!
            have he'1_b : sc.1.2 ⟨e'.val + 1, by omega⟩ = b := by
              rw [← sc.2 e' he'.1]; exact he'.2
            have h1 := compressIdx_succ sc.1.2 b e'.val (by omega) he'.2
            have h2 := compressIdx_strictMono sc.1.2 b he'1_b (i2 := ⟨e.val, by omega⟩) (by dsimp only; omega)
            change compressIdx sc.1.2 b ⟨e'.val, by omega⟩ = compressIdx sc.1.2 b ⟨e.val, by omega⟩ - 1 at heq
            omega
  have hset : ((cfgEdges sc b).image f).filter (fun x => x = 0 ∨ x - 1 ∉ (cfgEdges sc b).image f) =
      ((cfgEdges sc b).filter (fun e => e.val = 0 ∨ ∀ h : e.val - 1 < L - 1, ⟨e.val - 1, h⟩ ∉ sc.1.1)).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hx⟩
      have hx' : f e = 0 ∨ f e - 1 ∉ (cfgEdges sc b).image f := by
        simpa [Finset.mem_image] using hx
      exact ⟨e, ⟨he, (hiff e he).mp hx'⟩, rfl⟩
    · rintro ⟨e, ⟨he, hcond⟩, rfl⟩
      have hx' := (hiff e he).mpr hcond
      exact ⟨⟨e, he, rfl⟩, by simpa [Finset.mem_image] using hx'⟩
  rw [hset]
  exact Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))

private lemma runs_disjoint_shift (E1 E2 : Finset ℕ) (M1 : ℕ)
    (h1 : ∀ x ∈ E1, x + 1 < M1) :
    runs (E1 ∪ E2.image (· + M1)) = runs E1 + runs E2 := by
  let E2' := E2.image (· + M1)
  have hdisj : Disjoint E1 E2' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    obtain ⟨y, _, rfl⟩ := hx2
    have := h1 _ hx1
    omega
  have hfilt : (E1 ∪ E2').filter (fun x => x = 0 ∨ x - 1 ∉ E1 ∪ E2') =
      E1.filter (fun x => x = 0 ∨ x - 1 ∉ E1) ∪
      (E2.filter (fun y => y = 0 ∨ y - 1 ∉ E2)).image (· + M1) := by
    ext x
    simp only [E2', Finset.mem_filter, Finset.mem_union, Finset.mem_image, not_or]
    constructor
    · rintro ⟨hx1 | ⟨y, hy, rfl⟩, hcond⟩
      · left
        refine ⟨hx1, ?_⟩
        rcases hcond with rfl | ⟨hnot1, _⟩
        · left; rfl
        · right; exact hnot1
      · right
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        rcases hcond with h0 | ⟨_, hnot2⟩
        · left; omega
        · by_cases hy0 : y = 0
          · left; exact hy0
          · right; intro hym
            apply hnot2
            exact ⟨y - 1, hym, by omega⟩
    · rintro (⟨hx1, hcond⟩ | ⟨y, ⟨hy, hcond⟩, rfl⟩)
      · refine ⟨Or.inl hx1, ?_⟩
        rcases hcond with rfl | hnot1
        · left; rfl
        · right
          refine ⟨hnot1, ?_⟩
          rintro ⟨y, _, hyq⟩
          have := h1 x hx1
          omega
      · refine ⟨Or.inr ⟨y, hy, rfl⟩, ?_⟩
        rcases hcond with rfl | hnot2
        · by_cases hM1 : M1 = 0
          · left; omega
          · right
            refine ⟨?_, ?_⟩
            · intro hm1; have := h1 _ hm1; omega
            · rintro ⟨z, _, hz⟩; omega
        · right
          refine ⟨?_, ?_⟩
          · intro hm1; have := h1 _ hm1; omega
          · rintro ⟨z, hz, hzeq⟩
            apply hnot2
            have : z = y - 1 := by omega
            rwa [← this]
  unfold runs
  change ((E1 ∪ E2').filter (fun x => x = 0 ∨ x - 1 ∉ E1 ∪ E2')).card = _
  rw [hfilt, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1)]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_filter] at hx1
  rw [Finset.mem_image] at hx2
  obtain ⟨y, _, rfl⟩ := hx2
  have := h1 _ hx1.1
  omega

/-- Equivalence between `Fin n` and `Fin (Le n) ⊕ Fin (Lo n)` via parity. -/
private def splitParity (n : ℕ) : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n) where
  toFun i :=
    if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by unfold Le; omega⟩
    else Sum.inr ⟨i.val / 2, by unfold Lo; omega⟩
  invFun s :=
    match s with
    | Sum.inl j => ⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by have := j.isLt; unfold Lo at this; omega⟩
  left_inv i := by
    by_cases h : i.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega
  right_inv s := by
    cases s with
    | inl j => simp [Fin.ext_iff]
    | inr j => simp [Fin.ext_iff]; omega

private lemma splitParity_two_mul {n k : ℕ} (hk : 2 * k < n) :
    splitParity n ⟨2 * k, hk⟩ = Sum.inl ⟨k, by unfold Le; omega⟩ := by
  simp [splitParity, Fin.ext_iff]

private lemma splitParity_two_mul_add_one {n k : ℕ} (hk : 2 * k + 1 < n) :
    splitParity n ⟨2 * k + 1, hk⟩ = Sum.inr ⟨k, by unfold Lo; omega⟩ := by
  have hne : (2 * k + 1) % 2 ≠ 0 := by omega
  simp [splitParity, hne, Fin.ext_iff]; omega

/-- Equivalence between `Fin (n - 2)` and `Fin (Le n - 1) ⊕ Fin (Lo n - 1)`. -/
private def splitEdgeParity (n : ℕ) : Fin (n - 2) ≃ Fin (Le n - 1) ⊕ Fin (Lo n - 1) where
  toFun e :=
    if h : e.val % 2 = 0 then Sum.inl ⟨e.val / 2, by unfold Le; omega⟩
    else Sum.inr ⟨e.val / 2, by unfold Lo; omega⟩
  invFun s :=
    match s with
    | Sum.inl j => ⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by have := j.isLt; unfold Lo at this; omega⟩
  left_inv e := by
    by_cases h : e.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega
  right_inv s := by
    cases s with
    | inl j => simp [Fin.ext_iff]
    | inr j => simp [Fin.ext_iff]; omega

private def profileOf {n : ℕ} (p : Equiv.Perm (Fin n)) : (Fin (Le n) → Bool) × (Fin (Lo n) → Bool) :=
  (fun i => decide ((p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1),
   fun i => decide ((p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1))

private lemma card_perm_with_profile_and_edges {n : ℕ}
    (sce : PathCfg (Le n)) (sco : PathCfg (Lo n))
    (hve : cfgVe sce + cfgVe sco = Le n) :
    let S : Finset (Fin (n - 2)) :=
      sce.1.1.image (fun e => (splitEdgeParity n).symm (Sum.inl e)) ∪
      sco.1.1.image (fun e => (splitEdgeParity n).symm (Sum.inr e))
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      profileOf p = (sce.1.2, sco.1.2) ∧ ∀ e ∈ S, Violates p e)).card =
      2 ^ (cfgRuns sce false + cfgRuns sco false + cfgRuns sce true + cfgRuns sco true) *
      (Le n - (cfgKe sce + cfgKe sco)).factorial *
      (Lo n - (cfgKo sce + cfgKo sco)).factorial := by
  intro S
  set M1f := (Finset.univ.filter (fun i : Fin (Le n) => sce.1.2 i = false)).card
  set M2f := (Finset.univ.filter (fun i : Fin (Lo n) => sco.1.2 i = false)).card
  set M1t := (Finset.univ.filter (fun i : Fin (Le n) => sce.1.2 i = true)).card
  set M2t := (Finset.univ.filter (fun i : Fin (Lo n) => sco.1.2 i = true)).card
  have hM1f : M1f = cfgVe sce := by unfold M1f cfgVe; congr 1; ext i; simp
  have hM2f : M2f = cfgVe sco := by unfold M2f cfgVe; congr 1; ext i; simp
  have hMf : M1f + M2f = Le n := by rw [hM1f, hM2f]; exact hve
  have h1tot : M1f + M1t = Le n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Le n))))
      (p := fun i => sce.1.2 i = false)
    simpa [M1f, M1t] using this
  have h2tot : M2f + M2t = Lo n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (Lo n))))
      (p := fun i => sco.1.2 i = false)
    simpa [M2f, M2t] using this
  have hMt : M1t + M2t = Lo n := by omega
  -- Combined compressed edge sets on Fin (Le n) and Fin (Lo n)
  let Ef : Finset ℕ := compressEdges sce false ∪ (compressEdges sco false).image (· + M1f)
  let Et : Finset ℕ := compressEdges sce true ∪ (compressEdges sco true).image (· + M1t)
  have hEf_bound : ∀ x ∈ Ef, x + 1 < Le n := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · have := compressEdges_bound sce false x h1; omega
    · rw [Finset.mem_image] at h2; obtain ⟨y, hy, rfl⟩ := h2
      have := compressEdges_bound sco false y hy; omega
  have hEt_bound : ∀ x ∈ Et, x + 1 < Lo n := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · have := compressEdges_bound sce true x h1; omega
    · rw [Finset.mem_image] at h2; obtain ⟨y, hy, rfl⟩ := h2
      have := compressEdges_bound sco true y hy; omega
  have hEf_card : Ef.card = cfgKe sce + cfgKe sco := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1f),
      compressEdges_card, compressEdges_card]
    · rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2; obtain ⟨y, _, rfl⟩ := hx2
      have := compressEdges_bound sce false (y + M1f) hx1; omega
  have hEt_card : Et.card = cfgKo sce + cfgKo sco := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective M1t),
      compressEdges_card, compressEdges_card]
    · rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2; obtain ⟨y, _, rfl⟩ := hx2
      have := compressEdges_bound sce true (y + M1t) hx1; omega
  have hEf_runs : runs Ef = cfgRuns sce false + cfgRuns sco false := by
    rw [runs_disjoint_shift _ _ M1f (compressEdges_bound sce false),
      compressEdges_runs, compressEdges_runs]
  have hEt_runs : runs Et = cfgRuns sce true + cfgRuns sco true := by
    rw [runs_disjoint_shift _ _ M1t (compressEdges_bound sce true),
      compressEdges_runs, compressEdges_runs]
  -- Build equivalence `posEquiv : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n)` mapping false-positions to inl and true-positions to inr
  let toSlot : Fin n → Fin (Le n) ⊕ Fin (Lo n) := fun x =>
    match splitParity n x with
    | Sum.inl i =>
      if h : sce.1.2 i = false then Sum.inl ⟨compressIdx sce.1.2 false i, by have := compressIdx_lt sce.1.2 false i h; omega⟩
      else Sum.inr ⟨compressIdx sce.1.2 true i, by have := compressIdx_lt sce.1.2 true i (by cases h' : sce.1.2 i <;> simp_all); omega⟩
    | Sum.inr i =>
      if h : sco.1.2 i = false then Sum.inl ⟨M1f + compressIdx sco.1.2 false i, by have := compressIdx_lt sco.1.2 false i h; omega⟩
      else Sum.inr ⟨M1t + compressIdx sco.1.2 true i, by have := compressIdx_lt sco.1.2 true i (by cases h' : sco.1.2 i <;> simp_all); omega⟩
  have htoSlot_inj : Function.Injective toSlot := by
    intro x1 x2 heq
    apply (splitParity n).injective
    dsimp only [toSlot] at heq
    cases h1 : splitParity n x1 with
    | inl i1 =>
      cases h2 : splitParity n x2 with
      | inl i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sce.1.2 i1 = false <;> by_cases c2 : sce.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sce.1.2 false c1 hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sce.1.2 false c2 hgt; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sce.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have c2' : sce.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sce.1.2 true c1' hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sce.1.2 true c2' hgt; omega
      | inr i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sce.1.2 i1 = false <;> by_cases c2 : sco.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          have := compressIdx_lt sce.1.2 false i1 c1; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sce.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have := compressIdx_lt sce.1.2 true i1 c1'; omega
    | inr i1 =>
      cases h2 : splitParity n x2 with
      | inl i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sco.1.2 i1 = false <;> by_cases c2 : sce.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          have := compressIdx_lt sce.1.2 false i2 c2; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c2' : sce.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          have := compressIdx_lt sce.1.2 true i2 c2'; omega
      | inr i2 =>
        rw [h1, h2] at heq; dsimp only at heq
        by_cases c1 : sco.1.2 i1 = false <;> by_cases c2 : sco.1.2 i2 = false
        · simp only [dif_pos c1, dif_pos c2, Sum.inl.injEq, Fin.mk.injEq] at heq
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sco.1.2 false c1 hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sco.1.2 false c2 hgt; omega
        · simp only [dif_pos c1, dif_neg c2] at heq; cases heq
        · simp only [dif_neg c1, dif_pos c2] at heq; cases heq
        · simp only [dif_neg c1, dif_neg c2, Sum.inr.injEq, Fin.mk.injEq] at heq
          have c1' : sco.1.2 i1 = true := Bool.eq_true_of_not_eq_false c1
          have c2' : sco.1.2 i2 = true := Bool.eq_true_of_not_eq_false c2
          congr 1; rcases lt_trichotomy i1.val i2.val with hlt | hv | hgt
          · have := compressIdx_strictMono sco.1.2 true c1' hlt; omega
          · exact Fin.ext hv
          · have := compressIdx_strictMono sco.1.2 true c2' hgt; omega
  have hcard_eq : Fintype.card (Fin n) = Fintype.card (Fin (Le n) ⊕ Fin (Lo n)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold Le Lo; omega
  let posEquiv : Fin n ≃ Fin (Le n) ⊕ Fin (Lo n) :=
    Equiv.ofBijective toSlot ((Fintype.bijective_iff_injective_and_card toSlot).mpr ⟨htoSlot_inj, hcard_eq⟩)
  -- Now biject `Valid1D (Le n) Ef × Valid1D (Lo n) Et` with our filtered permutations!
  let buildPerm : Equiv.Perm (Fin (Le n)) × Equiv.Perm (Fin (Lo n)) → Equiv.Perm (Fin n) :=
    fun ⟨fe, fo⟩ => posEquiv.trans ((Equiv.sumCongr fe fo).trans (splitParity n).symm)
  have hbuild_inj : Function.Injective buildPerm := by
    rintro ⟨fe1, fo1⟩ ⟨fe2, fo2⟩ heq
    have hsum : Equiv.sumCongr fe1 fo1 = Equiv.sumCongr fe2 fo2 := by
      ext s
      have := congrArg (fun p => splitParity n (p (posEquiv.symm s))) heq
      simpa [buildPerm] using this
    apply Prod.ext
    · apply Equiv.ext; intro x
      have h := congrArg (fun e => e (Sum.inl x)) hsum
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h
      exact h
    · apply Equiv.ext; intro x
      have h := congrArg (fun e => e (Sum.inr x)) hsum
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h
      exact h
  have hcard_bij :
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
        profileOf p = (sce.1.2, sco.1.2) ∧ ∀ e ∈ S, Violates p e)).card =
      ((Finset.univ.filter (Valid1D (Le n) Ef)) ×ˢ (Finset.univ.filter (Valid1D (Lo n) Et))).card := by
    symm
    apply Finset.card_bij (fun fg _ => buildPerm fg)
    · rintro ⟨fe, fo⟩ hfg
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
      obtain ⟨hfe, hfo⟩ := hfg
      constructor
      · -- profileOf (buildPerm (fe, fo)) = (sce.1.2, sco.1.2)
        ext i
        · simp only [profileOf, buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot,
            splitParity_two_mul]
          by_cases hc : sce.1.2 i = false
          · simp [dif_pos hc, hc, splitParity]
          · have hc' : sce.1.2 i = true := Bool.eq_true_of_not_eq_false hc
            simp [dif_neg hc, hc', splitParity]
        · simp only [profileOf, buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot,
            splitParity_two_mul_add_one]
          by_cases hc : sco.1.2 i = false
          · simp [dif_pos hc, hc, splitParity]
          · have hc' : sco.1.2 i = true := Bool.eq_true_of_not_eq_false hc
            simp [dif_neg hc, hc', splitParity]
      · -- ∀ e ∈ S, Violates (buildPerm (fe, fo)) e
        intro e heS
        simp only [S, Finset.mem_union, Finset.mem_image] at heS
        rcases heS with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
        · unfold Violates
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hce : sce.1.2 ⟨e'.val, by omega⟩ = sce.1.2 ⟨e'.val + 1, by omega⟩ := sce.2 e' he'
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2]
          by_cases hc : sce.1.2 ⟨e'.val, by omega⟩ = false
          · have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hce, hc]
            simp only [dif_pos hc, dif_pos hc2, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
              Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sce.1.2 false e'.val (by omega) hc
            have hmemEf : compressIdx sce.1.2 false ⟨e'.val, by omega⟩ ∈ Ef := by
              apply Finset.mem_union_left
              unfold compressEdges
              exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc]⟩, rfl⟩
            have hd := hfe _ hmemEf (hEf_bound _ hmemEf)
            have hfin : (⟨compressIdx sce.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sce.1.2 false ⟨e'.val, by omega⟩ + 1, hEf_bound _ hmemEf⟩ := by
              ext; exact hidx
            rw [hfin]
            unfold Nat.dist at hd ⊢; omega
          · have hc' : sce.1.2 ⟨e'.val, by omega⟩ = true := Bool.eq_true_of_not_eq_false hc
            have hc2 : ¬ sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hce]; exact hc
            have hc2' : sce.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← hce, hc']
            simp only [dif_neg hc, dif_neg hc2, Equiv.sumCongr_apply, Sum.map_inr,
              splitParity, Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sce.1.2 true e'.val (by omega) hc'
            have hmemEt : compressIdx sce.1.2 true ⟨e'.val, by omega⟩ ∈ Et := by
              apply Finset.mem_union_left
              unfold compressEdges
              exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc']⟩, rfl⟩
            have hd := hfo _ hmemEt (hEt_bound _ hmemEt)
            have hfin : (⟨compressIdx sce.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 true ⟨e'.val + 1, by omega⟩ hc2'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sce.1.2 true ⟨e'.val, by omega⟩ + 1, hEt_bound _ hmemEt⟩ := by
              ext; exact hidx
            rw [hfin]
            unfold Nat.dist at hd ⊢; omega
        · unfold Violates
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hco : sco.1.2 ⟨e'.val, by omega⟩ = sco.1.2 ⟨e'.val + 1, by omega⟩ := sco.2 e' he'
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2]
          by_cases hc : sco.1.2 ⟨e'.val, by omega⟩ = false
          · have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hco, hc]
            simp only [dif_pos hc, dif_pos hc2, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
              Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sco.1.2 false e'.val (by omega) hc
            have hmemEf : compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f ∈ Ef := by
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              exact ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩,
                Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc]⟩, rfl⟩, rfl⟩
            have hd := hfe _ hmemEf (hEf_bound _ hmemEf)
            have hfin1 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f, by have := hEf_bound _ hmemEf; omega⟩ := by
              ext; dsimp; omega
            have hfin2 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
                ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f + 1, hEf_bound _ hmemEf⟩ := by
              ext; dsimp; omega
            rw [hfin1, hfin2]
            unfold Nat.dist at hd ⊢; omega
          · have hc' : sco.1.2 ⟨e'.val, by omega⟩ = true := Bool.eq_true_of_not_eq_false hc
            have hc2 : ¬ sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← hco]; exact hc
            have hc2' : sco.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← hco, hc']
            simp only [dif_neg hc, dif_neg hc2, Equiv.sumCongr_apply, Sum.map_inr,
              splitParity, Equiv.coe_fn_symm_mk]
            have hidx := compressIdx_succ sco.1.2 true e'.val (by omega) hc'
            have hmemEt : compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t ∈ Et := by
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              exact ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩,
                Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', by simp [hc']⟩, rfl⟩, rfl⟩
            have hd := hfo _ hmemEt (hEt_bound _ hmemEt)
            have hfin1 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val, by omega⟩ hc'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t, by have := hEt_bound _ hmemEt; omega⟩ := by
              ext; dsimp; omega
            have hfin2 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val + 1, by omega⟩ hc2'; omega⟩ : Fin (Lo n)) =
                ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t + 1, hEt_bound _ hmemEt⟩ := by
              ext; dsimp; omega
            rw [hfin1, hfin2]
            unfold Nat.dist at hd ⊢; omega
    · intro fg1 _ fg2 _ h; exact hbuild_inj h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hprof, hviol⟩ := hp
      -- Extract fe and fo from `q := posEquiv.symm.trans (p.trans (splitParity n))`
      let q : Equiv.Perm (Fin (Le n) ⊕ Fin (Lo n)) := posEquiv.symm.trans (p.trans (splitParity n))
      have hq_pres : ∀ x : Fin n, (posEquiv x).isLeft = (splitParity n (p x)).isLeft := by
        intro x
        have hpe : ∀ i : Fin (Le n), decide ((p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1) = sce.1.2 i :=
          congrFun (congrArg Prod.fst hprof)
        have hpo : ∀ i : Fin (Lo n), decide ((p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1) = sco.1.2 i :=
          congrFun (congrArg Prod.snd hprof)
        simp only [posEquiv, Equiv.ofBijective_apply, toSlot]
        cases hsp : splitParity n x with
        | inl i =>
          have hx : x = ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩ := by
            have := congrArg (splitParity n).symm hsp
            rw [Equiv.symm_apply_apply] at this
            exact this
          subst hx
          have hci := hpe i
          cases hc : sce.1.2 i
          · simp only [hc, ↓reduceDIte, Sum.isLeft_inl]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 0 := by
              have := of_decide_eq_false hci; omega
            simp [splitParity, hmod]
          · simp only [hc, Bool.true_eq_false, ↓reduceDIte, Sum.isLeft_inr]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1 := of_decide_eq_true hci
            simp [splitParity, show (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 ≠ 0 by omega]
        | inr i =>
          have hx : x = ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩ := by
            have := congrArg (splitParity n).symm hsp
            rw [Equiv.symm_apply_apply] at this
            exact this
          subst hx
          have hci := hpo i
          cases hc : sco.1.2 i
          · simp only [hc, ↓reduceDIte, Sum.isLeft_inl]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 0 := by
              have := of_decide_eq_false hci; omega
            simp [splitParity, hmod]
          · simp only [hc, Bool.true_eq_false, ↓reduceDIte, Sum.isLeft_inr]
            rw [hc] at hci
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := of_decide_eq_true hci
            simp [splitParity, show (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 ≠ 0 by omega]
      have hq_inl : ∀ a : Fin (Le n), ∃ b : Fin (Le n), q (Sum.inl a) = Sum.inl b := by
        intro a
        have h := hq_pres (posEquiv.symm (Sum.inl a))
        simp only [Equiv.apply_symm_apply, Sum.isLeft_inl] at h
        cases hq : q (Sum.inl a) with
        | inl b => exact ⟨b, rfl⟩
        | inr b =>
          have : (q (Sum.inl a)).isLeft = false := by simp [hq]
          rw [show splitParity n (p (posEquiv.symm (Sum.inl a))) = q (Sum.inl a) from rfl] at h
          rw [this] at h; cases h
      have hq_inr : ∀ a : Fin (Lo n), ∃ b : Fin (Lo n), q (Sum.inr a) = Sum.inr b := by
        intro a
        have h := hq_pres (posEquiv.symm (Sum.inr a))
        simp only [Equiv.apply_symm_apply, Sum.isLeft_inr] at h
        cases hq : q (Sum.inr a) with
        | inl b =>
          have : (q (Sum.inr a)).isLeft = true := by simp [hq]
          rw [show splitParity n (p (posEquiv.symm (Sum.inr a))) = q (Sum.inr a) from rfl] at h
          rw [this] at h; cases h
        | inr b => exact ⟨b, rfl⟩
      choose fe_fn hfe_fn using hq_inl
      choose fo_fn hfo_fn using hq_inr
      have hfe_inj : Function.Injective fe_fn := by
        intro a1 a2 h
        have : q (Sum.inl a1) = q (Sum.inl a2) := by rw [hfe_fn, hfe_fn, h]
        exact Sum.inl.inj (q.injective this)
      have hfo_inj : Function.Injective fo_fn := by
        intro a1 a2 h
        have : q (Sum.inr a1) = q (Sum.inr a2) := by rw [hfo_fn, hfo_fn, h]
        exact Sum.inr.inj (q.injective this)
      let fe : Equiv.Perm (Fin (Le n)) := Equiv.ofBijective fe_fn (Finite.injective_iff_bijective.mp hfe_inj)
      let fo : Equiv.Perm (Fin (Lo n)) := Equiv.ofBijective fo_fn (Finite.injective_iff_bijective.mp hfo_inj)
      have hbuild_eq : buildPerm (fe, fo) = p := by
        apply Equiv.ext; intro x
        have hq_eq : Equiv.sumCongr fe fo (posEquiv x) = q (posEquiv x) := by
          cases hpx : posEquiv x with
          | inl a => simp [fe, hfe_fn a]
          | inr a => simp [fo, hfo_fn a]
        have := congrArg (splitParity n).symm hq_eq
        simpa [buildPerm, q] using this
      refine ⟨(fe, fo), ?_, hbuild_eq⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · -- Valid1D (Le n) Ef fe
        intro x hx hxlt
        simp only [Ef, Finset.mem_union, Finset.mem_image, compressEdges, cfgEdges,
          Finset.mem_filter, beq_iff_eq] at hx
        rcases hx with ⟨e', ⟨he', hc⟩, rfl⟩ | ⟨y, ⟨e', ⟨he', hc⟩, rfl⟩, rfl⟩
        · have heS : (splitEdgeParity n).symm (Sum.inl e') ∈ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← sce.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
            Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sce.1.2 false e'.val (by omega) hc
          have hfin : (⟨compressIdx sce.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sce.1.2 false ⟨e'.val, by omega⟩ + 1, hxlt⟩ := by ext; exact hidx
          rw [hfin] at hv
          unfold Nat.dist at hv ⊢; omega
        · have heS : (splitEdgeParity n).symm (Sum.inr e') ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = false := by rw [← sco.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl, splitParity,
            Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sco.1.2 false e'.val (by omega) hc
          have hfin1 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f, by omega⟩ := by ext; dsimp; omega
          have hfin2 : (⟨M1f + compressIdx sco.1.2 false ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 false ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Le n)) =
              ⟨compressIdx sco.1.2 false ⟨e'.val, by omega⟩ + M1f + 1, hxlt⟩ := by ext; dsimp; omega
          rw [hfin1, hfin2] at hv
          unfold Nat.dist at hv ⊢; omega
      · -- Valid1D (Lo n) Et fo
        intro x hx hxlt
        simp only [Et, Finset.mem_union, Finset.mem_image, compressEdges, cfgEdges,
          Finset.mem_filter, beq_iff_eq] at hx
        rcases hx with ⟨e', ⟨he', hc⟩, rfl⟩ | ⟨y, ⟨e', ⟨he', hc⟩, rfl⟩, rfl⟩
        · have heS : (splitEdgeParity n).symm (Sum.inl e') ∈ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inl e')).val = 2 * e'.val := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val, by omega⟩ =
              Sum.inl ⟨e'.val, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inl e')).val + 2, by omega⟩ =
              Sum.inl ⟨e'.val + 1, by have := e'.isLt; unfold Le at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inl e')).val + 2 = 2 * (e'.val + 1) := by omega
            simp only [h2]; exact splitParity_two_mul _
          have hc2 : sce.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← sce.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, Bool.true_eq_false, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
            splitParity, Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sce.1.2 true e'.val (by omega) hc
          have hfin : (⟨compressIdx sce.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sce.1.2 true ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sce.1.2 true ⟨e'.val, by omega⟩ + 1, hxlt⟩ := by ext; exact hidx
          rw [hfin] at hv
          unfold Nat.dist at hv ⊢; omega
        · have heS : (splitEdgeParity n).symm (Sum.inr e') ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e', he', rfl⟩)
          have hv := hviol _ heS
          rw [← hbuild_eq] at hv
          unfold Violates at hv
          have hval : ((splitEdgeParity n).symm (Sum.inr e')).val = 2 * e'.val + 1 := rfl
          have hsp1 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            simp only [hval]; exact splitParity_two_mul_add_one _
          have hsp2 : splitParity n ⟨((splitEdgeParity n).symm (Sum.inr e')).val + 2, by rw [hval]; have := e'.isLt; unfold Lo at this; omega⟩ =
              Sum.inr ⟨e'.val + 1, by have := e'.isLt; unfold Lo at this ⊢; omega⟩ := by
            have h2 : ((splitEdgeParity n).symm (Sum.inr e')).val + 2 = 2 * (e'.val + 1) + 1 := by omega
            simp only [h2]; exact splitParity_two_mul_add_one _
          have hc2 : sco.1.2 ⟨e'.val + 1, by omega⟩ = true := by rw [← sco.2 e' he', hc]
          simp only [buildPerm, Equiv.trans_apply, posEquiv, Equiv.ofBijective_apply, toSlot, hsp1, hsp2] at hv
          simp only [hc, hc2, Bool.true_eq_false, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
            splitParity, Equiv.coe_fn_symm_mk] at hv
          have hidx := compressIdx_succ sco.1.2 true e'.val (by omega) hc
          have hfin1 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val, by omega⟩ hc; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t, by omega⟩ := by ext; dsimp; omega
          have hfin2 : (⟨M1t + compressIdx sco.1.2 true ⟨e'.val + 1, by omega⟩, by have := compressIdx_lt sco.1.2 true ⟨e'.val + 1, by omega⟩ hc2; omega⟩ : Fin (Lo n)) =
              ⟨compressIdx sco.1.2 true ⟨e'.val, by omega⟩ + M1t + 1, hxlt⟩ := by ext; dsimp; omega
          rw [hfin1, hfin2] at hv
          unfold Nat.dist at hv ⊢; omega
  rw [hcard_bij, Finset.card_product, card_valid1D Ef.card (Le n) Ef rfl hEf_bound,
    card_valid1D Et.card (Lo n) Et rfl hEt_bound, hEf_runs, hEt_runs, hEf_card, hEt_card]
  ring

private lemma a_eq_path_sum (n : ℕ) :
    (a n : ℤ) = ∑ sce : PathCfg (Le n), ∑ sco : PathCfg (Lo n),
      if cfgVe sce + cfgVe sco = Le n then
        cfgWeight sce * cfgWeight sco *
          ((Le n - (cfgKe sce + cfgKe sco)).factorial : ℤ) *
          ((Lo n - (cfgKo sce + cfgKo sco)).factorial : ℤ)
      else 0 := by
  rw [a_eq_ie]
  -- Partition each `S` by `profileOf p`, then re-index `S` via `splitEdgeParity n`
  have hpart : ∀ S : Finset (Fin (n - 2)),
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e)).card : ℤ) =
        ∑ ce : Fin (Le n) → Bool, ∑ co : Fin (Lo n) → Bool,
          ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
            profileOf p = (ce, co) ∧ ∀ e ∈ S, Violates p e)).card : ℤ) := by
    intro S
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ e ∈ S, Violates p e))
      (t := (Finset.univ : Finset ((Fin (Le n) → Bool) × (Fin (Lo n) → Bool))))
      (f := profileOf) (fun _ _ => Finset.mem_univ _)
    rw [hcard, Nat.cast_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ce _
    apply Finset.sum_congr rfl; intro co _
    congr 2; ext p; simp [and_comm]
  simp_rw [hpart]
  -- Re-index S : Finset (Fin (n - 2)) as (Se, So) : Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1))
  let toS : Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1)) → Finset (Fin (n - 2)) :=
    fun ⟨Se, So⟩ =>
      Se.image (fun e => (splitEdgeParity n).symm (Sum.inl e)) ∪
      So.image (fun e => (splitEdgeParity n).symm (Sum.inr e))
  have htoS_bij : Function.Bijective toS := by
    let invS : Finset (Fin (n - 2)) → Finset (Fin (Le n - 1)) × Finset (Fin (Lo n - 1)) :=
      fun S =>
        (Finset.univ.filter (fun e => (splitEdgeParity n).symm (Sum.inl e) ∈ S),
         Finset.univ.filter (fun e => (splitEdgeParity n).symm (Sum.inr e) ∈ S))
    refine Function.bijective_iff_has_inverse.mpr ⟨invS, ?_, ?_⟩
    · rintro ⟨Se, So⟩
      ext e
      · simp only [invS, toS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inl.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, or_false]
      · simp only [invS, toS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Equiv.apply_eq_iff_eq, Sum.inr.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, false_or]
    · intro S
      ext e
      simp only [toS, invS, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases h : splitEdgeParity n e with
      | inl e' =>
        have he : e = (splitEdgeParity n).symm (Sum.inl e') := by rw [← h, Equiv.symm_apply_apply]
        rw [he]
        simp
      | inr e' =>
        have he : e = (splitEdgeParity n).symm (Sum.inr e') := by rw [← h, Equiv.symm_apply_apply]
        rw [he]
        simp
  rw [← Fintype.sum_equiv (Equiv.ofBijective toS htoS_bij) _ _ (fun _ => rfl)]
  simp only [Equiv.ofBijective_apply]
  rw [Fintype.sum_prod_type]
  -- Pull ∑ ce, ∑ co inside and match with PathCfg
  have hcard_toS : ∀ Se So, (toS (Se, So)).card = Se.card + So.card := by
    intro Se So
    unfold toS
    have hinj1 : Function.Injective (fun e => (splitEdgeParity n).symm (Sum.inl e)) :=
      (splitEdgeParity n).symm.injective.comp Sum.inl_injective
    have hinj2 : Function.Injective (fun e => (splitEdgeParity n).symm (Sum.inr e)) :=
      (splitEdgeParity n).symm.injective.comp Sum.inr_injective
    rw [Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨e1, _, rfl⟩ := hx1
    obtain ⟨e2, _, h2⟩ := hx2
    have := (splitEdgeParity n).symm.injective h2
    cases this
  -- Swap sums to ∑ (Se, ce), ∑ (So, co)
  have hzero_bad : ∀ Se So ce co,
      (¬ (∀ e ∈ Se, ce ⟨e.val, by omega⟩ = ce ⟨e.val + 1, by omega⟩) ∨
       ¬ (∀ e ∈ So, co ⟨e.val, by omega⟩ = co ⟨e.val + 1, by omega⟩) ∨
       (Finset.univ.filter (fun i : Fin (Le n) => !ce i)).card +
       (Finset.univ.filter (fun i : Fin (Lo n) => !co i)).card ≠ Le n) →
      (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
        profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card = 0 := by
    intro Se So ce co hbad
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hprof, hviol⟩
    rcases hbad with hbe | hbo | hbv
    · apply hbe
      intro e he
      have hv := hviol _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      unfold Violates at hv
      have h1 : ce ⟨e.val, by omega⟩ = decide ((p ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1) :=
        (congrFun (congrArg Prod.fst hprof) ⟨e.val, by omega⟩).symm
      have h2 : ce ⟨e.val + 1, by omega⟩ = decide ((p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1) := by
        have ht := (congrFun (congrArg Prod.fst hprof) ⟨e.val + 1, by omega⟩).symm
        dsimp only [profileOf] at ht
        have hfin : (⟨2 * (e.val + 1), by have := e.isLt; unfold Le at this; omega⟩ : Fin n) =
            ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at ht; exact ht
      rw [h1, h2]
      have hval : ((splitEdgeParity n).symm (Sum.inl e)).val = 2 * e.val := rfl
      have hfin1 : (⟨((splitEdgeParity n).symm (Sum.inl e)).val, by omega⟩ : Fin n) =
          ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext hval
      have hfin2 : (⟨((splitEdgeParity n).symm (Sum.inl e)).val + 2, by omega⟩ : Fin n) =
          ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩ := Fin.ext (by dsimp; rw [hval])
      rw [hfin1, hfin2] at hv
      unfold Nat.dist at hv
      by_cases hp1 : (p ⟨2 * e.val, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1
      · have hp2 : (p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 = 1 := by omega
        simp [hp1, hp2]
      · have hp2 : (p ⟨2 * e.val + 2, by have := e.isLt; unfold Le at this; omega⟩).val % 2 ≠ 1 := by omega
        simp [hp1, hp2]
    · apply hbo
      intro e he
      have hv := hviol _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      unfold Violates at hv
      have h1 : co ⟨e.val, by omega⟩ = decide ((p ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1) :=
        (congrFun (congrArg Prod.snd hprof) ⟨e.val, by omega⟩).symm
      have h2 : co ⟨e.val + 1, by omega⟩ = decide ((p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1) := by
        have ht := (congrFun (congrArg Prod.snd hprof) ⟨e.val + 1, by omega⟩).symm
        dsimp only [profileOf] at ht
        have hfin : (⟨2 * (e.val + 1) + 1, by have := e.isLt; unfold Lo at this; omega⟩ : Fin n) =
            ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at ht; exact ht
      rw [h1, h2]
      have hval : ((splitEdgeParity n).symm (Sum.inr e)).val = 2 * e.val + 1 := rfl
      have hfin1 : (⟨((splitEdgeParity n).symm (Sum.inr e)).val, by omega⟩ : Fin n) =
          ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext hval
      have hfin2 : (⟨((splitEdgeParity n).symm (Sum.inr e)).val + 2, by omega⟩ : Fin n) =
          ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩ := Fin.ext (by dsimp; rw [hval])
      rw [hfin1, hfin2] at hv
      unfold Nat.dist at hv
      by_cases hp1 : (p ⟨2 * e.val + 1, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1
      · have hp2 : (p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := by omega
        simp [hp1, hp2]
      · have hp2 : (p ⟨2 * e.val + 3, by have := e.isLt; unfold Lo at this; omega⟩).val % 2 ≠ 1 := by omega
        simp [hp1, hp2]
    · apply hbv
      -- Number of positions with even output value equals number of even values in Fin n, which is Le n!
      have htot : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card = Le n := by
        have hbij : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card =
            (Finset.univ.filter (fun y : Fin n => y.val % 2 = 0)).card := by
          apply Finset.card_bij (fun x _ => p x)
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
          · intro x1 _ x2 _ h; exact p.injective h
          · intro y hy; exact ⟨p.symm y, by simpa using hy, by simp⟩
        rw [hbij]
        have hbij2 : (Finset.univ.filter (fun y : Fin n => y.val % 2 = 0)).card = (Finset.univ : Finset (Fin (Le n))).card := by
          apply Finset.card_bij (fun y hy => ⟨y.val / 2, by unfold Le; omega⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro y1 hy1 y2 hy2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
            simp only [Fin.mk.injEq] at h
            ext; omega
          · intro j _
            exact ⟨⟨2 * j.val, by have := j.isLt; unfold Le at this; omega⟩, by simp, by ext; simp⟩
        rw [hbij2, Finset.card_univ, Fintype.card_fin]
      have hsplit : (Finset.univ.filter (fun x : Fin n => (p x).val % 2 = 0)).card =
          (Finset.univ.filter (fun i : Fin (Le n) => !ce i)).card +
          (Finset.univ.filter (fun i : Fin (Lo n) => !co i)).card := by
        rw [← Finset.card_disjSum]
        apply Finset.card_bij (fun x _ => splitParity n x)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          cases hsp : splitParity n x with
          | inl i =>
            have hx' : x = ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩ := by
              have := congrArg (splitParity n).symm hsp; rw [Equiv.symm_apply_apply] at this; exact this
            rw [hx'] at hx
            have h1 := congrFun (congrArg Prod.fst hprof) i
            dsimp only [profileOf] at h1
            simp only [Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← h1]; simp [hx]
          | inr i =>
            have hx' : x = ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩ := by
              have := congrArg (splitParity n).symm hsp; rw [Equiv.symm_apply_apply] at this; exact this
            rw [hx'] at hx
            have h1 := congrFun (congrArg Prod.snd hprof) i
            dsimp only [profileOf] at h1
            simp only [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← h1]; simp [hx]
        · intro x1 _ x2 _ h; exact (splitParity n).injective h
        · intro s hs
          cases s with
          | inl i =>
            simp only [Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have h1 := congrFun (congrArg Prod.fst hprof) i
            dsimp only [profileOf] at h1
            rw [← h1] at hs
            have hmod : (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 0 := by
              have : ¬ (p ⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩).val % 2 = 1 := by simpa using hs
              omega
            exact ⟨⟨2 * i.val, by have := i.isLt; unfold Le at this; omega⟩, by simp [hmod], splitParity_two_mul _⟩
          | inr i =>
            simp only [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have h1 := congrFun (congrArg Prod.snd hprof) i
            dsimp only [profileOf] at h1
            rw [← h1] at hs
            have hmod : (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 0 := by
              have : ¬ (p ⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩).val % 2 = 1 := by simpa using hs
              omega
            exact ⟨⟨2 * i.val + 1, by have := i.isLt; unfold Lo at this; omega⟩, by simp [hmod], splitParity_two_mul_add_one _⟩
      rw [hsplit] at htot; exact htot
  -- Rewrite LHS as sum over PathCfg (Le n) × PathCfg (Lo n)
  let F : (Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool)) →
          (Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool)) → ℤ :=
    fun ⟨Se, ce⟩ ⟨So, co⟩ =>
      (-1 : ℤ) ^ (Se.card + So.card) *
        ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
          profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card : ℤ)
  have hlhs : ∑ Se : Finset (Fin (Le n - 1)), ∑ So : Finset (Fin (Lo n - 1)),
      (-1 : ℤ) ^ (toS (Se, So)).card *
        ∑ ce : Fin (Le n) → Bool, ∑ co : Fin (Lo n) → Bool,
          ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
            profileOf p = (ce, co) ∧ ∀ e ∈ toS (Se, So), Violates p e)).card : ℤ) =
      ∑ pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool),
        ∑ po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool), F pe po := by
    simp_rw [hcard_toS, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro Se _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ce _
    rw [Fintype.sum_prod_type]
  rw [hlhs]
  -- Restrict to PathCfg (Le n) and PathCfg (Lo n) since invalid terms vanish
  have hsub1 : ∀ pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool),
      ∑ po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool), F pe po =
        ∑ sco : PathCfg (Lo n), F pe sco.1 := by
    intro pe
    rw [← Fintype.sum_subtype_add_sum_subtype
      (p := fun po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool) =>
        ∀ e ∈ po.1, po.2 ⟨e.val, by omega⟩ = po.2 ⟨e.val + 1, by omega⟩)]
    have h0 : ∑ x : {po : Finset (Fin (Lo n - 1)) × (Fin (Lo n) → Bool) //
        ¬ ∀ e ∈ po.1, po.2 ⟨e.val, by omega⟩ = po.2 ⟨e.val + 1, by omega⟩}, F pe x.1 = 0 := by
      apply Finset.sum_eq_zero; intro x _
      dsimp only [F]
      rw [hzero_bad pe.1 x.1.1 pe.2 x.1.2 (Or.inr (Or.inl x.2))]
      simp
    rw [h0, add_zero]
  simp_rw [hsub1]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool) =>
      ∀ e ∈ pe.1, pe.2 ⟨e.val, by omega⟩ = pe.2 ⟨e.val + 1, by omega⟩)]
  have h0e : ∑ x : {pe : Finset (Fin (Le n - 1)) × (Fin (Le n) → Bool) //
      ¬ ∀ e ∈ pe.1, pe.2 ⟨e.val, by omega⟩ = pe.2 ⟨e.val + 1, by omega⟩},
      ∑ sco : PathCfg (Lo n), F x.1 sco.1 = 0 := by
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro sco _
    dsimp only [F]
    rw [hzero_bad x.1.1 sco.1.1 x.1.2 sco.1.2 (Or.inl x.2)]
    simp
  rw [h0e, add_zero]
  apply Finset.sum_congr rfl; intro sce _
  apply Finset.sum_congr rfl; intro sco _
  dsimp only [F]
  split_ifs with hve
  · rw [card_perm_with_profile_and_edges sce sco hve]
    unfold cfgWeight
    push_cast
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  · rw [hzero_bad sce.1.1 sco.1.1 sce.1.2 sco.1.2 (Or.inr (Or.inr hve))]
    simp

/-! ### Part 3: Fast computable 3D path-DP and correctness proof -/

private def zipAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys

private def zipAdd2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => zipAdd x y :: zipAdd2 xs ys

private def zipAdd3 : List (List (List ℤ)) → List (List (List ℤ)) → List (List (List ℤ))
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => zipAdd2 x y :: zipAdd3 xs ys

private def scale3 (c : ℤ) : List (List (List ℤ)) → List (List (List ℤ)) :=
  List.map (List.map (List.map (fun x => c * x)))

private def shiftVe (t : List (List (List ℤ))) : List (List (List ℤ)) := [] :: t
private def shiftKe (t : List (List (List ℤ))) : List (List (List ℤ)) := t.map (fun m => [] :: m)
private def shiftKo (t : List (List (List ℤ))) : List (List (List ℤ)) := t.map (fun m => m.map (fun r => 0 :: r))

private def get1 (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0
private def get2 (l : List (List ℤ)) (i j : ℕ) : ℤ := get1 (l.getD i []) j
private def get3 (l : List (List (List ℤ))) (i j k : ℕ) : ℤ := get2 (l.getD i []) j k

private lemma get1_zipAdd : ∀ (xs ys : List ℤ) (i : ℕ),
    get1 (zipAdd xs ys) i = get1 xs i + get1 ys i
  | [], ys, i => by simp [zipAdd, get1]
  | x :: xs, [], i => by simp [zipAdd, get1]
  | x :: xs, y :: ys, 0 => by simp [zipAdd, get1]
  | x :: xs, y :: ys, i + 1 => by simp only [zipAdd, get1, List.getD_cons_succ]; exact get1_zipAdd xs ys i

private lemma get2_zipAdd2 : ∀ (xs ys : List (List ℤ)) (i j : ℕ),
    get2 (zipAdd2 xs ys) i j = get2 xs i j + get2 ys i j
  | [], ys, i, j => by simp [zipAdd2, get2, get1]
  | x :: xs, [], i, j => by simp [zipAdd2, get2, get1]
  | x :: xs, y :: ys, 0, j => by simp [zipAdd2, get2, get1_zipAdd]
  | x :: xs, y :: ys, i + 1, j => by simp only [zipAdd2, get2, List.getD_cons_succ]; exact get2_zipAdd2 xs ys i j

private lemma get3_zipAdd3 : ∀ (xs ys : List (List (List ℤ))) (i j k : ℕ),
    get3 (zipAdd3 xs ys) i j k = get3 xs i j k + get3 ys i j k
  | [], ys, i, j, k => by simp [zipAdd3, get3, get2, get1]
  | x :: xs, [], i, j, k => by simp [zipAdd3, get3, get2, get1]
  | x :: xs, y :: ys, 0, j, k => by simp [zipAdd3, get3, get2_zipAdd2]
  | x :: xs, y :: ys, i + 1, j, k => by simp only [zipAdd3, get3, List.getD_cons_succ]; exact get3_zipAdd3 xs ys i j k

private lemma get1_map_mul (c : ℤ) : ∀ (xs : List ℤ) (i : ℕ),
    get1 (xs.map (c * ·)) i = c * get1 xs i
  | [], i => by simp [get1]
  | x :: xs, 0 => by simp [get1]
  | x :: xs, i + 1 => by simp only [List.map_cons, get1, List.getD_cons_succ]; exact get1_map_mul c xs i

private lemma get2_map_mul (c : ℤ) : ∀ (m : List (List ℤ)) (j k : ℕ),
    get2 (m.map (·.map (c * ·))) j k = c * get2 m j k
  | [], _, _ => by simp [get2, get1]
  | _ :: _, 0, _ => by simp [get2, get1_map_mul]
  | _ :: xs, j + 1, k => by simp only [List.map_cons, get2, List.getD_cons_succ]; exact get2_map_mul c xs j k

private lemma get3_scale3 (c : ℤ) (t : List (List (List ℤ))) (i j k : ℕ) :
    get3 (scale3 c t) i j k = c * get3 t i j k := by
  unfold scale3 get3
  induction t generalizing i with
  | nil => simp [get2, get1]
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]; exact get2_map_mul c x j k
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

private lemma get3_shiftVe (t : List (List (List ℤ))) (i j k : ℕ) :
    get3 (shiftVe t) i j k = if i = 0 then 0 else get3 t (i - 1) j k := by
  cases i <;> simp [shiftVe, get3, get2, get1]

private lemma get3_shiftKe (t : List (List (List ℤ))) (i j k : ℕ) :
    get3 (shiftKe t) i j k = if j = 0 then 0 else get3 t i (j - 1) k := by
  unfold shiftKe get3 get2
  induction t generalizing i with
  | nil => cases j <;> simp [get1]
  | cons x xs ih =>
    cases i with
    | zero => cases j <;> simp [get1]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

private lemma get2_shiftKo : ∀ (m : List (List ℤ)) (j k : ℕ),
    get2 (m.map (fun r => 0 :: r)) j k = if k = 0 then 0 else get2 m j (k - 1)
  | [], _, k => by cases k <;> simp [get2, get1]
  | _ :: _, 0, k => by cases k <;> simp [get2, get1]
  | _ :: xs, j + 1, k => by simp only [List.map_cons, get2, List.getD_cons_succ]; exact get2_shiftKo xs j k

private lemma get3_shiftKo (t : List (List (List ℤ))) (i j k : ℕ) :
    get3 (shiftKo t) i j k = if k = 0 then 0 else get3 t i j (k - 1) := by
  unfold shiftKo get3
  induction t generalizing i with
  | nil => cases k <;> simp [get2, get1]
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]; exact get2_shiftKo x j k
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

private structure DPState where
  w00 : List (List (List ℤ))
  w01 : List (List (List ℤ))
  w10 : List (List (List ℤ))
  w11 : List (List (List ℤ))
  deriving DecidableEq

private def dpStep (s : DPState) : DPState :=
  let tot := zipAdd3 (zipAdd3 s.w00 s.w01) (zipAdd3 s.w10 s.w11)
  let e0 := zipAdd3 (scale3 (-2) s.w00) (scale3 (-1) s.w01)
  let e1 := zipAdd3 (scale3 (-2) s.w10) (scale3 (-1) s.w11)
  { w00 := shiftVe tot
    w01 := shiftVe (shiftKe e0)
    w10 := tot
    w11 := shiftKo e1 }

private def dpInit : DPState :=
  { w00 := [[], [[1]]]
    w01 := []
    w10 := [[[1]]]
    w11 := [] }

private def dpRun : ℕ → DPState
  | 0 => dpInit
  | k + 1 => dpStep (dpRun k)

private def dpTotal : ℕ → List (List (List ℤ))
  | 0 => [[[1]]]
  | k + 1 =>
    let s := dpRun k
    zipAdd3 (zipAdd3 s.w00 s.w01) (zipAdd3 s.w10 s.w11)

private abbrev lastColor {k : ℕ} (sc : PathCfg (k + 1)) : Bool :=
  sc.1.2 ⟨k, Nat.lt_succ_self k⟩

private def lastEdge {k : ℕ} (sc : PathCfg (k + 1)) : Bool :=
  if h : 0 < k then decide (⟨k - 1, by omega⟩ ∈ sc.1.1) else false

private def exactBucket (k : ℕ) (lc le_ : Bool) (ve ke ko : ℕ) : ℤ :=
  ∑ sc : PathCfg (k + 1),
    if lastColor sc = lc ∧ lastEdge sc = le_ ∧ cfgVe sc = ve ∧ cfgKe sc = ke ∧ cfgKo sc = ko
    then cfgWeight sc else 0

private def exactTotal (L ve ke ko : ℕ) : ℤ :=
  ∑ sc : PathCfg L,
    if cfgVe sc = ve ∧ cfgKe sc = ke ∧ cfgKo sc = ko then cfgWeight sc else 0

private lemma exactTotal_succ (k ve ke ko : ℕ) :
    exactTotal (k + 1) ve ke ko =
      exactBucket k false false ve ke ko + exactBucket k false true ve ke ko +
      exactBucket k true false ve ke ko + exactBucket k true true ve ke ko := by
  unfold exactTotal exactBucket
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro sc _
  cases hlc : lastColor sc <;> cases hle : lastEdge sc <;> simp

private lemma dpRun_correct : ∀ (k ve ke ko : ℕ),
    get3 (dpRun k).w00 ve ke ko = exactBucket k false false ve ke ko ∧
    get3 (dpRun k).w01 ve ke ko = exactBucket k false true ve ke ko ∧
    get3 (dpRun k).w10 ve ke ko = exactBucket k true false ve ke ko ∧
    get3 (dpRun k).w11 ve ke ko = exactBucket k true true ve ke ko
  | 0, ve, ke, ko => by
    classical
    -- PathCfg 1 has exactly 2 elements: c 0 = false and c 0 = true, with S = ∅
    let sc0 : PathCfg 1 := ⟨(∅, fun _ => false), by simp⟩
    let sc1 : PathCfg 1 := ⟨(∅, fun _ => true), by simp⟩
    have huniv : (Finset.univ : Finset (PathCfg 1)) = {sc0, sc1} := by
      ext sc
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hS : sc.1.1 = ∅ := by ext e; exact Fin.elim0 e
      cases hc : sc.1.2 0
      · left; apply Subtype.ext; apply Prod.ext hS; ext i; fin_cases i; exact hc
      · right; apply Subtype.ext; apply Prod.ext hS; ext i; fin_cases i; exact hc
    have hne : sc0 ≠ sc1 := by
      intro h; have := congrFun (congrArg (fun x => x.1.2) h) 0; simp [sc0, sc1] at this
    have hve0 : cfgVe sc0 = 1 := by decide
    have hve1 : cfgVe sc1 = 0 := by decide
    have hke0 : cfgKe sc0 = 0 := by simp [cfgKe, cfgEdges, sc0]
    have hke1 : cfgKe sc1 = 0 := by simp [cfgKe, cfgEdges, sc1]
    have hko0 : cfgKo sc0 = 0 := by simp [cfgKo, cfgEdges, sc0]
    have hko1 : cfgKo sc1 = 0 := by simp [cfgKo, cfgEdges, sc1]
    have hw0 : cfgWeight sc0 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc0]
    have hw1 : cfgWeight sc1 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc1]
    have hlc0 : lastColor sc0 = false := rfl
    have hlc1 : lastColor sc1 = true := rfl
    have hle0 : lastEdge sc0 = false := rfl
    have hle1 : lastEdge sc1 = false := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold exactBucket; rw [huniv, Finset.sum_pair hne]
      simp only [hlc0, hlc1, hle0, hle1, hve0, hve1, hke0, hke1, hko0, hko1, hw0, hw1,
        Bool.true_eq_false, false_and, ↓reduceIte, add_zero, true_and]
      rcases ve with _ | _ | ve <;> rcases ke with _ | ke <;> rcases ko with _ | ko <;>
        simp [dpRun, dpInit, get3, get2, get1]
    · unfold exactBucket; rw [huniv, Finset.sum_pair hne]
      simp [hlc0, hlc1, hle0, hle1, dpRun, dpInit, get3, get2, get1]
    · unfold exactBucket; rw [huniv, Finset.sum_pair hne]
      simp only [hlc0, hlc1, hle0, hle1, hve0, hve1, hke0, hke1, hko0, hko1, hw0, hw1,
        Bool.false_eq_true, false_and, ↓reduceIte, zero_add, true_and]
      rcases ve with _ | ve <;> rcases ke with _ | ke <;> rcases ko with _ | ko <;>
        simp [dpRun, dpInit, get3, get2, get1]
    · unfold exactBucket; rw [huniv, Finset.sum_pair hne]
      simp [hlc0, hlc1, hle0, hle1, dpRun, dpInit, get3, get2, get1]
  | k + 1, ve, ke, ko => by
    -- Biject PathCfg (k + 2) with {(sc, cNew, eNew) : PathCfg (k + 1) × Bool × Bool | eNew → cNew = lastColor sc}
    let prefixOf : PathCfg (k + 2) → PathCfg (k + 1) := fun sc =>
      ⟨(Finset.univ.filter (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1)) ∈ sc.1.1),
        fun i : Fin (k + 1) => sc.1.2 ⟨i.val, by omega⟩), by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact sc.2 ⟨e.val, by omega⟩ he⟩
    let extendCfg : PathCfg (k + 1) → Bool → Bool → Option (PathCfg (k + 2)) :=
      fun sc cNew eNew =>
        if hok : eNew = true → cNew = lastColor sc then
          some ⟨(sc.1.1.image (fun e => ⟨e.val, by omega⟩) ∪
                  (if eNew then {⟨k, Nat.lt_succ_self k⟩} else ∅),
                 fun i : Fin (k + 2) => if h : i.val < k + 1 then sc.1.2 ⟨i.val, h⟩ else cNew), by
            intro e he
            simp only [Finset.mem_union, Finset.mem_image] at he
            rcases he with ⟨e', he', rfl⟩ | he_last
            · simp only [show e'.val < k + 1 by omega, show e'.val + 1 < k + 1 by omega, ↓reduceDIte]
              exact sc.2 e' he'
            · split_ifs at he_last with heN
              · rw [Finset.mem_singleton] at he_last
                subst he_last
                simp only [Nat.lt_succ_self, ↓reduceDIte, lt_irrefl]
                have h := (hok heN).symm
                unfold lastColor at h
                exact h
              · simp at he_last⟩
        else none
    -- Key stats of `sc' = extendCfg sc cNew eNew`
    have hstep_stats : ∀ (sc : PathCfg (k + 1)) (cNew eNew : Bool) (sc' : PathCfg (k + 2)),
        extendCfg sc cNew eNew = some sc' →
        lastColor sc' = cNew ∧
        lastEdge sc' = eNew ∧
        cfgVe sc' = cfgVe sc + (if cNew = false then 1 else 0) ∧
        cfgKe sc' = cfgKe sc + (if eNew = true ∧ cNew = false then 1 else 0) ∧
        cfgKo sc' = cfgKo sc + (if eNew = true ∧ cNew = true then 1 else 0) ∧
        cfgWeight sc' = cfgWeight sc *
          (if eNew = false then 1 else if lastEdge sc = false then -2 else -1) := by
      intro sc cNew eNew sc' hext
      unfold extendCfg at hext
      by_cases hok : eNew = true → cNew = lastColor sc
      swap
      · rw [dif_neg hok] at hext; cases hext
      rw [dif_pos hok] at hext
      injection hext with hsc'
      have hlc' : lastColor sc' = cNew := by rw [← hsc']; simp [lastColor]
      have hle' : lastEdge sc' = eNew := by
        rw [← hsc']
        unfold lastEdge
        simp only [Nat.succ_pos, ↓reduceDIte, Finset.mem_union, Finset.mem_image]
        cases eNew
        · simp; intro x _; have := x.isLt; omega
        · simp
      have hve' : cfgVe sc' = cfgVe sc + (if cNew = false then 1 else 0) := by
        rw [← hsc']
        unfold cfgVe
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
        · simp [Fin.last]
      have hdisj : Disjoint (sc.1.1.image (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))))
          (if eNew = true then {⟨k, Nat.lt_succ_self k⟩} else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1; obtain ⟨a, _, rfl⟩ := hx1
        split_ifs at hx2
        · rw [Finset.mem_singleton] at hx2; simp [Fin.ext_iff] at hx2; omega
        · simp at hx2
      have hcedges : ∀ b : Bool,
          cfgEdges sc' b =
          (cfgEdges sc b).image (fun e => ⟨e.val, by omega⟩) ∪
            (if eNew = true ∧ cNew = b then {⟨k, Nat.lt_succ_self k⟩} else ∅) := by
        intro b
        rw [← hsc']
        ext e
        simp only [cfgEdges, Finset.mem_filter, Finset.mem_union, Finset.mem_image, beq_iff_eq]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩ | hlast, hcb⟩
          · left
            simp only [show a.val < k + 1 by omega, ↓reduceDIte] at hcb
            exact ⟨a, ⟨ha, hcb⟩, rfl⟩
          · right
            split_ifs at hlast with heN
            · rw [Finset.mem_singleton] at hlast; subst hlast
              simp only [Nat.lt_succ_self, ↓reduceDIte] at hcb
              have hcb' : cNew = b := by rw [hok heN]; exact hcb
              simp [heN, hcb']
            · simp at hlast
        · rintro (⟨a, ⟨ha, hcb⟩, rfl⟩ | hlast)
          · exact ⟨Or.inl ⟨a, ha, rfl⟩, by simp [show a.val < k + 1 by omega, hcb]⟩
          · split_ifs at hlast with hcond
            · rw [Finset.mem_singleton] at hlast; subst hlast
              refine ⟨Or.inr (by simp [hcond.1]), ?_⟩
              dsimp only
              simp only [Nat.lt_succ_self, ↓reduceDIte]
              have hcb : lastColor sc = b := by rw [← hok hcond.1, hcond.2]
              exact hcb
            · simp at hlast
      have hke' : cfgKe sc' = cfgKe sc + (if eNew = true ∧ cNew = false then 1 else 0) := by
        unfold cfgKe
        rw [hcedges false, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
        · split_ifs <;> simp
        · exact hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
            (by split_ifs <;> simp_all)
      have hko' : cfgKo sc' = cfgKo sc + (if eNew = true ∧ cNew = true then 1 else 0) := by
        unfold cfgKo
        rw [hcedges true, Finset.card_union_of_disjoint,
          Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
        · split_ifs <;> simp
        · exact hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
            (by split_ifs <;> simp_all)
      have hruns_b : ∀ b : Bool,
          cfgRuns sc' b =
          cfgRuns sc b + (if eNew = true ∧ cNew = b ∧ lastEdge sc = false then 1 else 0) := by
        intro b
        unfold cfgRuns
        rw [hcedges b, ← hsc']
        dsimp only
        rw [Finset.filter_union, Finset.card_union_of_disjoint]
        · congr 1
          · rw [← Finset.card_image_of_injective
              (f := fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))) _
              (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
            apply congrArg Finset.card
            ext x
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union, not_or]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hcond⟩
              refine ⟨a, ⟨ha, ?_⟩, rfl⟩
              rcases hcond with h0 | hnot
              · exact Or.inl h0
              · right; intro hlt hm
                exact (hnot (by omega)).1 ⟨⟨a.val - 1, hlt⟩, hm, rfl⟩
            · rintro ⟨a, ⟨ha, hcond⟩, rfl⟩
              refine ⟨⟨a, ha, rfl⟩, ?_⟩
              rcases hcond with h0 | hnot
              · exact Or.inl h0
              · right; intro hlt
                refine ⟨?_, ?_⟩
                · rintro ⟨a', ha', haeq⟩
                  have : a' = ⟨a.val - 1, by omega⟩ := Fin.ext (by simpa [Fin.ext_iff] using haeq)
                  exact hnot (by omega) (this ▸ ha')
                · split_ifs
                  · rw [Finset.mem_singleton]; intro heq; simp [Fin.ext_iff] at heq; omega
                  · simp
          · by_cases hcond : eNew = true ∧ cNew = b
            · simp only [hcond, and_self, ↓reduceIte, true_and, Finset.filter_singleton]
              have hle_iff : (k = 0 ∨ ∀ h : k - 1 < k + 2 - 1,
                  (⟨k - 1, h⟩ : Fin (k + 2 - 1)) ∉ sc.1.1.image (fun e : Fin k => (⟨e.val, by omega⟩ : Fin (k + 1))) ∪
                    {⟨k, Nat.lt_succ_self k⟩}) ↔ lastEdge sc = false := by
                unfold lastEdge
                by_cases hk0 : k = 0
                · subst hk0; simp
                · simp only [hk0, false_or, show 0 < k by omega, ↓reduceDIte, decide_eq_false_iff_not,
                    Finset.mem_union, Finset.mem_image, not_or]
                  constructor
                  · intro h hm
                    exact (h (by omega)).1 ⟨⟨k - 1, by omega⟩, hm, rfl⟩
                  · intro hnot _
                    refine ⟨?_, ?_⟩
                    · rintro ⟨a', ha', haeq⟩
                      have : a' = ⟨k - 1, by omega⟩ := Fin.ext (by simpa [Fin.ext_iff] using haeq)
                      exact hnot (this ▸ ha')
                    · rw [Finset.mem_singleton]; intro heq; simp [Fin.ext_iff] at heq; omega
              split_ifs with hp hl hl
              · simp
              · exact absurd (hle_iff.mp hp) hl
              · exact absurd (hle_iff.mpr hl) hp
              · simp
            · have hcond' : ¬ (eNew = true ∧ cNew = b ∧ lastEdge sc = false) := fun h => hcond ⟨h.1, h.2.1⟩
              simp [hcond, hcond']
        · exact (hdisj.mono (Finset.image_subset_image (Finset.filter_subset _ _))
            (by split_ifs <;> simp_all)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hw' : cfgWeight sc' = cfgWeight sc *
          (if eNew = false then 1 else if lastEdge sc = false then -2 else -1) := by
        have hcard_u : sc'.1.1.card = sc.1.1.card + (if eNew = true then 1 else 0) := by
          rw [← hsc']
          dsimp only
          rw [Finset.card_union_of_disjoint,
            Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h))]
          · split_ifs <;> simp
          · exact hdisj
        unfold cfgWeight
        rw [hruns_b false, hruns_b true, hcard_u]
        cases eNew <;> cases cNew <;> cases hle : lastEdge sc <;> simp [pow_add] <;> ring
      exact ⟨hlc', hle', hve', hke', hko', hw'⟩
    -- Express each bucket at k+1 as a sum over PathCfg (k+1) using extendCfg!
    have hbucket_eq : ∀ (lc le_ : Bool),
        exactBucket (k + 1) lc le_ ve ke ko =
          ∑ sc : PathCfg (k + 1),
            match extendCfg sc lc le_ with
            | some sc' => if cfgVe sc' = ve ∧ cfgKe sc' = ke ∧ cfgKo sc' = ko then cfgWeight sc' else 0
            | none => 0 := by
      intro lc le_
      unfold exactBucket
      rw [← Finset.sum_filter]
      have hfilt_eq : ∑ sc : PathCfg (k + 1),
          (match extendCfg sc lc le_ with
          | some sc' => if cfgVe sc' = ve ∧ cfgKe sc' = ke ∧ cfgKo sc' = ko then cfgWeight sc' else 0
          | none => 0) =
          ∑ sc ∈ Finset.univ.filter (fun sc : PathCfg (k + 1) =>
            ∃ sc', extendCfg sc lc le_ = some sc' ∧ cfgVe sc' = ve ∧ cfgKe sc' = ke ∧ cfgKo sc' = ko),
            match extendCfg sc lc le_ with
            | some sc' => cfgWeight sc'
            | none => 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro sc _
        cases hext : extendCfg sc lc le_ with
        | none => simp
        | some sc' => by_cases h : cfgVe sc' = ve ∧ cfgKe sc' = ke ∧ cfgKo sc' = ko <;> simp [h]
      rw [hfilt_eq]
      symm
      apply Finset.sum_bij (fun sc hsc =>
        (extendCfg sc lc le_).get (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc
          obtain ⟨sc', hsc', _⟩ := hsc; simp [hsc']))
      · intro sc hsc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc ⊢
        obtain ⟨sc', hsc', hve', hke', hko'⟩ := hsc
        have hget : (extendCfg sc lc le_).get (by rw [hsc']; rfl) = sc' := by simp [hsc']
        rw [hget]
        have hs := hstep_stats sc lc le_ sc' hsc'
        exact ⟨hs.1, hs.2.1, hve', hke', hko'⟩
      · intro sc1 hsc1 sc2 hsc2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc1 hsc2
        obtain ⟨sc1', h1, _⟩ := hsc1
        obtain ⟨sc2', h2, _⟩ := hsc2
        have hsc_eq : sc1' = sc2' := by simpa [h1, h2] using heq
        subst hsc_eq
        -- prefixOf recovers sc from sc'
        have hpre : ∀ sc, extendCfg sc lc le_ = some sc1' → prefixOf sc1' = sc := by
          intro sc hext
          unfold extendCfg at hext
          by_cases hok : le_ = true → lc = lastColor sc
          · rw [dif_pos hok] at hext; injection hext with hsc'; subst hsc'
            apply Subtype.ext; apply Prod.ext
            · ext e
              simp only [prefixOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image]
              constructor
              · rintro (⟨a, ha, haeq⟩ | hlast)
                · have : a = e := Fin.ext (by simpa [Fin.ext_iff] using haeq); rwa [← this]
                · split_ifs at hlast
                  · rw [Finset.mem_singleton] at hlast; simp [Fin.ext_iff] at hlast; omega
                  · simp at hlast
              · intro he; exact Or.inl ⟨e, he, rfl⟩
            · ext i; simp [prefixOf, i.isLt]
          · rw [dif_neg hok] at hext; cases hext
        rw [← hpre sc1 h1, hpre sc2 h2]
      · intro sc' hsc'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc'
        obtain ⟨hlc', hle', hve', hke', hko'⟩ := hsc'
        let sc := prefixOf sc'
        have hok : le_ = true → lc = lastColor sc := by
          intro hleT
          rw [← hle'] at hleT
          unfold lastEdge at hleT
          simp only [Nat.succ_pos, ↓reduceDIte, decide_eq_true_eq] at hleT
          have := sc'.2 ⟨k, Nat.lt_succ_self k⟩ hleT
          rw [← hlc']; exact this.symm
        have hext : extendCfg sc lc le_ = some sc' := by
          unfold extendCfg
          rw [dif_pos hok]
          congr 1; apply Subtype.ext; apply Prod.ext
          · ext e
            simp only [Finset.mem_union, Finset.mem_image, sc, prefixOf, Finset.mem_filter,
              Finset.mem_univ, true_and]
            by_cases hek : e.val < k
            · constructor
              · rintro (⟨a, ha, haeq⟩ | hlast)
                · rw [← haeq]; exact ha
                · split_ifs at hlast
                  · rw [Finset.mem_singleton] at hlast; simp [Fin.ext_iff] at hlast; omega
                  · simp at hlast
              · intro he
                exact Or.inl ⟨⟨e.val, hek⟩, he, Fin.ext rfl⟩
            · have he_eq : e = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := e.isLt; omega)
              subst he_eq
              constructor
              · rintro (⟨a, _, ha⟩ | hlast)
                · simp [Fin.ext_iff] at ha; omega
                · split_ifs at hlast with hleT
                  · rw [← hle'] at hleT
                    unfold lastEdge at hleT
                    simpa [Nat.succ_pos] using hleT
                  · simp at hlast
              · intro hm
                right
                have hleT : le_ = true := by
                  rw [← hle']; unfold lastEdge; simpa [Nat.succ_pos] using hm
                simp [hleT]
          · ext i
            by_cases hi : i.val < k + 1
            · dsimp only [prefixOf]; rw [dif_pos hi]
            · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
              subst hi_eq; simp [← hlc', lastColor]
        refine ⟨sc, ?_, by simp [hext]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨sc', hext, hve', hke', hko'⟩
      · intro sc hsc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsc
        obtain ⟨sc', hsc', _⟩ := hsc
        simp [hsc']
    -- Now verify all 4 components of dpStep!
    have ih := dpRun_correct k
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- w00
      simp only [dpRun, dpStep, get3_shiftVe, get3_zipAdd3]
      rw [hbucket_eq false false]
      by_cases hve0 : ve = 0
      · subst hve0
        simp only [↓reduceIte]
        symm; apply Finset.sum_eq_zero; intro sc _
        have hok : false = true → false = lastColor sc := by simp
        obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc false false = some sc' :=
          ⟨_, by unfold extendCfg; rw [dif_pos hok]⟩
        rw [hsc']
        have hs := hstep_stats sc false false sc' hsc'
        simp [hs.2.2.1]
      · simp only [hve0, ↓reduceIte]
        rw [(ih (ve - 1) ke ko).1, (ih (ve - 1) ke ko).2.1, (ih (ve - 1) ke ko).2.2.1,
          (ih (ve - 1) ke ko).2.2.2, ← add_assoc, ← exactTotal_succ]
        unfold exactTotal
        apply Finset.sum_congr rfl; intro sc _
        have hok : false = true → false = lastColor sc := by simp
        obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc false false = some sc' :=
          ⟨_, by unfold extendCfg; rw [dif_pos hok]⟩
        rw [hsc']
        have hs := hstep_stats sc false false sc' hsc'
        simp only [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, ↓reduceIte,
          Bool.false_eq_true, false_and, add_zero, mul_one]
        have hiff : cfgVe sc + 1 = ve ↔ cfgVe sc = ve - 1 := by omega
        simp [hiff]
    · -- w01
      simp only [dpRun, dpStep, get3_shiftVe, get3_shiftKe, get3_zipAdd3, get3_scale3]
      rw [hbucket_eq false true]
      by_cases hve0 : ve = 0
      · subst hve0; simp only [↓reduceIte]; symm; apply Finset.sum_eq_zero; intro sc _
        cases hsc' : extendCfg sc false true with
        | none => rfl
        | some sc' =>
          have hs := hstep_stats sc false true sc' hsc'
          simp [hs.2.2.1]
      · simp only [hve0, ↓reduceIte]
        by_cases hke0 : ke = 0
        · subst hke0; simp only [↓reduceIte]; symm; apply Finset.sum_eq_zero; intro sc _
          cases hsc' : extendCfg sc false true with
          | none => rfl
          | some sc' =>
            have hs := hstep_stats sc false true sc' hsc'
            simp [hs.2.2.2.1]
        · simp only [hke0, ↓reduceIte]
          rw [(ih (ve - 1) (ke - 1) ko).1, (ih (ve - 1) (ke - 1) ko).2.1]
          unfold exactBucket
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro sc _
          by_cases hlc : lastColor sc = false
          · obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc false true = some sc' :=
              ⟨_, by unfold extendCfg; rw [dif_pos (fun _ => hlc.symm)]⟩
            rw [hsc']
            have hs := hstep_stats sc false true sc' hsc'
            simp only [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, ↓reduceIte,
              Bool.true_eq_false, and_false, add_zero, hlc, true_and]
            have h1 : cfgVe sc + 1 = ve ↔ cfgVe sc = ve - 1 := by omega
            have h2 : cfgKe sc + 1 = ke ↔ cfgKe sc = ke - 1 := by omega
            simp only [h1, h2]
            cases hle : lastEdge sc <;>
              by_cases h1' : cfgVe sc = ve - 1 <;> by_cases h2' : cfgKe sc = ke - 1 <;> by_cases h3' : cfgKo sc = ko <;>
              simp [h1', h2', h3', hle] <;> ring
          · have hnone : extendCfg sc false true = none := by
              unfold extendCfg; rw [dif_neg (fun h => hlc (h rfl).symm)]
            rw [hnone]
            simp [hlc]
    · -- w10
      simp only [dpRun, dpStep, get3_zipAdd3]
      rw [hbucket_eq true false]
      rw [(ih ve ke ko).1, (ih ve ke ko).2.1, (ih ve ke ko).2.2.1,
        (ih ve ke ko).2.2.2, ← add_assoc, ← exactTotal_succ]
      unfold exactTotal
      apply Finset.sum_congr rfl; intro sc _
      have hok : false = true → true = lastColor sc := by simp
      obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc true false = some sc' :=
        ⟨_, by unfold extendCfg; rw [dif_pos hok]⟩
      rw [hsc']
      have hs := hstep_stats sc true false sc' hsc'
      simp [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
    · -- w11
      simp only [dpRun, dpStep, get3_shiftKo, get3_zipAdd3, get3_scale3]
      rw [hbucket_eq true true]
      by_cases hko0 : ko = 0
      · subst hko0; simp only [↓reduceIte]; symm; apply Finset.sum_eq_zero; intro sc _
        cases hsc' : extendCfg sc true true with
        | none => rfl
        | some sc' =>
          have hs := hstep_stats sc true true sc' hsc'
          simp [hs.2.2.2.2.1]
      · simp only [hko0, ↓reduceIte]
        rw [(ih ve ke (ko - 1)).2.2.1, (ih ve ke (ko - 1)).2.2.2]
        unfold exactBucket
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro sc _
        by_cases hlc : lastColor sc = true
        · obtain ⟨sc', hsc'⟩ : ∃ sc', extendCfg sc true true = some sc' :=
            ⟨_, by unfold extendCfg; rw [dif_pos (fun _ => hlc.symm)]⟩
          rw [hsc']
          have hs := hstep_stats sc true true sc' hsc'
          simp only [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, ↓reduceIte,
            Bool.true_eq_false, and_false, add_zero, hlc, true_and]
          have h3 : cfgKo sc + 1 = ko ↔ cfgKo sc = ko - 1 := by omega
          simp only [h3]
          cases hle : lastEdge sc <;>
            by_cases h1' : cfgVe sc = ve <;> by_cases h2' : cfgKe sc = ke <;> by_cases h3' : cfgKo sc = ko - 1 <;>
            simp [h1', h2', h3', hle] <;> ring
        · have hnone : extendCfg sc true true = none := by
            unfold extendCfg; rw [dif_neg (fun h => hlc (h rfl).symm)]
          rw [hnone]
          simp [hlc]

private lemma dpTotal_correct (L ve ke ko : ℕ) :
    get3 (dpTotal L) ve ke ko = exactTotal L ve ke ko := by
  cases L with
  | zero =>
    let sc0 : PathCfg 0 := ⟨(∅, Fin.elim0), by simp⟩
    have huniv : (Finset.univ : Finset (PathCfg 0)) = {sc0} := by
      ext sc; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext; apply Prod.ext
      · ext e; exact Fin.elim0 e
      · ext i; exact Fin.elim0 i
    unfold exactTotal; rw [huniv, Finset.sum_singleton]
    have hve : cfgVe sc0 = 0 := by simp [cfgVe, sc0]
    have hke : cfgKe sc0 = 0 := by simp [cfgKe, cfgEdges, sc0]
    have hko : cfgKo sc0 = 0 := by simp [cfgKo, cfgEdges, sc0]
    have hw : cfgWeight sc0 = 1 := by simp [cfgWeight, cfgRuns, cfgEdges, sc0]
    rw [hve, hke, hko, hw]
    rcases ve with _ | ve <;> rcases ke with _ | ke <;> rcases ko with _ | ko <;>
      simp [dpTotal, get3, get2, get1]
  | succ k =>
    unfold dpTotal
    simp only [get3_zipAdd3]
    have h := dpRun_correct k ve ke ko
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2, exactTotal_succ]
    ring

/-! ### Part 4: Fast 2D convolution and verification of all 9 recurrences -/

private def sum1 (le lo ke ko : ℕ) : List ℤ → ℤ
  | [] => 0
  | w :: ws => w * ((le - ke).factorial : ℤ) * ((lo - ko).factorial : ℤ) + sum1 le lo ke (ko + 1) ws

private def sum2 (le lo ke : ℕ) : List (List ℤ) → ℤ
  | [] => 0
  | row :: rows => sum1 le lo ke 0 row + sum2 le lo (ke + 1) rows

private def mulRow (rowA rowB : List ℤ) : List ℤ :=
  rowA.foldr (fun x acc => zipAdd (rowB.map (x * ·)) (0 :: acc)) []

private def mul2 (a b : List (List ℤ)) : List (List ℤ) :=
  a.foldr (fun rowA acc => zipAdd2 (b.map (mulRow rowA)) ([] :: acc)) []

private def computeA (n : ℕ) : ℤ :=
  let le := Le n
  let lo := Lo n
  let te := dpTotal le
  let to_ := dpTotal lo
  let conv := (List.range (le + 1)).foldl (fun acc v1 =>
    zipAdd2 acc (mul2 (te.getD v1 []) (to_.getD (le - v1) []))) []
  sum2 le lo 0 conv

private lemma sum1_zipAdd (le lo ke : ℕ) : ∀ (ko : ℕ) (xs ys : List ℤ),
    sum1 le lo ke ko (zipAdd xs ys) = sum1 le lo ke ko xs + sum1 le lo ke ko ys
  | _, [], ys => by simp [zipAdd, sum1]
  | _, x :: xs, [] => by simp [zipAdd, sum1]
  | ko, x :: xs, y :: ys => by
    simp only [zipAdd, sum1, sum1_zipAdd le lo ke (ko + 1) xs ys]; ring

private lemma sum2_zipAdd2 (le lo : ℕ) : ∀ (ke : ℕ) (xs ys : List (List ℤ)),
    sum2 le lo ke (zipAdd2 xs ys) = sum2 le lo ke xs + sum2 le lo ke ys
  | _, [], ys => by simp [zipAdd2, sum2]
  | _, x :: xs, [] => by simp [zipAdd2, sum2]
  | ke, x :: xs, y :: ys => by
    simp only [zipAdd2, sum2, sum1_zipAdd, sum2_zipAdd2 le lo (ke + 1) xs ys]; ring

private lemma sum1_map_mul (le lo ke : ℕ) (c : ℤ) : ∀ (ko : ℕ) (xs : List ℤ),
    sum1 le lo ke ko (xs.map (c * ·)) = c * sum1 le lo ke ko xs
  | _, [] => by simp [sum1]
  | ko, x :: xs => by
    simp only [List.map_cons, sum1, sum1_map_mul le lo ke c (ko + 1) xs]; ring

private lemma sum1_eq_finset (le lo ke : ℕ) : ∀ (ko N : ℕ) (xs : List ℤ),
    xs.length ≤ N →
    sum1 le lo ke ko xs = ∑ j ∈ Finset.range N, get1 xs j * ((le - ke).factorial : ℤ) * ((lo - (ko + j)).factorial : ℤ)
  | ko, N, [], _ => by simp [sum1, get1]
  | ko, 0, x :: xs, hlen => by simp at hlen
  | ko, N + 1, x :: xs, hlen => by
    rw [Finset.sum_range_succ', sum1, sum1_eq_finset le lo ke (ko + 1) N xs (by simpa using hlen)]
    simp only [get1, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [show ko + (j + 1) = ko + 1 + j by omega]

private lemma sum1_mulRow (le lo ke : ℕ) : ∀ (ko : ℕ) (rowA rowB : List ℤ),
    sum1 le lo ke ko (mulRow rowA rowB) =
      ∑ j ∈ Finset.range rowA.length, get1 rowA j * sum1 le lo ke (ko + j) rowB
  | ko, [], rowB => by simp [mulRow, sum1]
  | ko, x :: xs, rowB => by
    unfold mulRow
    simp only [List.foldr_cons, sum1_zipAdd, sum1_map_mul, sum1, zero_mul, zero_add,
      List.length_cons, Finset.sum_range_succ']
    change x * sum1 le lo ke ko rowB + sum1 le lo ke (ko + 1) (mulRow xs rowB) = _
    rw [sum1_mulRow le lo ke (ko + 1) xs rowB]
    simp only [get1, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [show ko + (j + 1) = ko + 1 + j by omega]

private lemma sum2_map_mulRow (le lo : ℕ) (rowA : List ℤ) : ∀ (ke : ℕ) (b : List (List ℤ)),
    sum2 le lo ke (b.map (mulRow rowA)) =
      ∑ ko1 ∈ Finset.range rowA.length, get1 rowA ko1 *
        ∑ ke2 ∈ Finset.range b.length,
          sum1 le lo (ke + ke2) ko1 (b.getD ke2 [])
  | ke, [] => by simp [sum2]
  | ke, rowB :: bs => by
    simp only [List.map_cons, sum2, sum1_mulRow, sum2_map_mulRow le lo rowA (ke + 1) bs,
      List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
      Nat.add_zero, Nat.zero_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ko1 _
    rw [mul_add, add_comm (get1 rowA ko1 * sum1 le lo ke ko1 rowB)]
    congr 1
    congr 1
    apply Finset.sum_congr rfl; intro ke2 _
    rw [show ke + (ke2 + 1) = ke + 1 + ke2 by omega]

private lemma sum2_mul2 (le lo : ℕ) : ∀ (ke : ℕ) (a b : List (List ℤ)),
    sum2 le lo ke (mul2 a b) =
      ∑ ke1 ∈ Finset.range a.length, ∑ ko1 ∈ Finset.range (a.getD ke1 []).length,
        get2 a ke1 ko1 *
          ∑ ke2 ∈ Finset.range b.length, ∑ ko2 ∈ Finset.range (b.getD ke2 []).length,
            get2 b ke2 ko2 * ((le - (ke + ke1 + ke2)).factorial : ℤ) * ((lo - (ko1 + ko2)).factorial : ℤ)
  | ke, [], b => by simp [mul2, sum2]
  | ke, rowA :: as, b => by
    unfold mul2
    simp only [List.foldr_cons, sum2_zipAdd2, sum2_map_mulRow, sum2, sum1, zero_add,
      List.length_cons, Finset.sum_range_succ']
    change _ + sum2 le lo (ke + 1) (mul2 as b) = _
    rw [sum2_mul2 le lo (ke + 1) as b]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro ke1 _
      simp only [List.getD_cons_succ, get2]
      apply Finset.sum_congr rfl; intro ko1 _
      congr 1; apply Finset.sum_congr rfl; intro ke2 _
      apply Finset.sum_congr rfl; intro ko2 _
      rw [show ke + (ke1 + 1) + ke2 = ke + 1 + ke1 + ke2 by omega]
    · simp only [List.getD_cons_zero, get2, Nat.add_zero]
      apply Finset.sum_congr rfl; intro ko1 _
      congr 1; apply Finset.sum_congr rfl; intro ke2 _
      rw [sum1_eq_finset le lo (ke + ke2) ko1 (b.getD ke2 []).length (b.getD ke2 []) le_rfl]

private lemma dpTotal_get3_eq_zero_of_gt (L ve ke ko : ℕ)
    (h : L < ve ∨ L < ke ∨ L < ko) : get3 (dpTotal L) ve ke ko = 0 := by
  rw [dpTotal_correct]
  unfold exactTotal
  apply Finset.sum_eq_zero; intro sc _
  split_ifs with hm
  · exfalso
    obtain ⟨hve, hke, hko⟩ := hm
    have h1 : cfgVe sc ≤ L := by
      unfold cfgVe
      calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
        _ = L := by simp
    have h2 : cfgKe sc ≤ L := by
      unfold cfgKe cfgEdges
      calc _ ≤ (Finset.univ : Finset (Fin (L - 1))).card := Finset.card_le_univ _
        _ = L - 1 := by simp
        _ ≤ L := by omega
    have h3 : cfgKo sc ≤ L := by
      unfold cfgKo cfgEdges
      calc _ ≤ (Finset.univ : Finset (Fin (L - 1))).card := Finset.card_le_univ _
        _ = L - 1 := by simp
        _ ≤ L := by omega
    omega
  · rfl

private lemma sum_get2_ext (a : List (List ℤ)) (N M : ℕ)
    (hzero : ∀ i j, (N ≤ i ∨ M ≤ j) → get2 a i j = 0)
    (f : ℕ → ℕ → ℤ) :
    ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range (a.getD i []).length, get2 a i j * f i j =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, get2 a i j * f i j := by
  let P := max a.length N
  have h1 : ∀ i, ∑ j ∈ Finset.range (a.getD i []).length, get2 a i j * f i j =
      ∑ j ∈ Finset.range M, get2 a i j * f i j := by
    intro i
    let Q := max (a.getD i []).length M
    have hL : ∑ j ∈ Finset.range (a.getD i []).length, get2 a i j * f i j =
        ∑ j ∈ Finset.range Q, get2 a i j * f i j := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro j _ hnot
      rw [Finset.mem_range] at hnot
      have h0 : get2 a i j = 0 := by
        unfold get2 get1
        rw [List.getD_eq_default _ _ (by omega)]
      simp [h0]
    have hR : ∑ j ∈ Finset.range M, get2 a i j * f i j =
        ∑ j ∈ Finset.range Q, get2 a i j * f i j := by
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro j _ hnot
      rw [Finset.mem_range] at hnot
      simp [hzero i j (Or.inr (by omega))]
    rw [hL, hR]
  simp_rw [h1]
  have hL : ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range M, get2 a i j * f i j =
      ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range M, get2 a i j * f i j := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro i _ hnot
    rw [Finset.mem_range] at hnot
    apply Finset.sum_eq_zero; intro j _
    have h0 : get2 a i j = 0 := by
      unfold get2 get1
      rw [List.getD_eq_default a _ (by omega)]
      simp
    simp [h0]
  have hR : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, get2 a i j * f i j =
      ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range M, get2 a i j * f i j := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro i _ hnot
    rw [Finset.mem_range] at hnot
    apply Finset.sum_eq_zero; intro j _
    simp [hzero i j (Or.inl (by omega))]
  rw [hL, hR]

private lemma sum2_foldl_zipAdd2 (le lo : ℕ) (g : ℕ → List (List ℤ)) :
    ∀ (l : List ℕ) (acc : List (List ℤ)),
      sum2 le lo 0 (l.foldl (fun a x => zipAdd2 a (g x)) acc) =
        sum2 le lo 0 acc + (l.map (fun x => sum2 le lo 0 (g x))).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons,
      sum2_foldl_zipAdd2 le lo g xs, sum2_zipAdd2]
    ring

private lemma a_eq_computeA (n : ℕ) : (a n : ℤ) = computeA n := by
  rw [a_eq_path_sum]
  unfold computeA
  rw [sum2_foldl_zipAdd2, sum2, zero_add]
  have hlist_sum : ((List.range (Le n + 1)).map (fun v1 =>
      sum2 (Le n) (Lo n) 0 (mul2 ((dpTotal (Le n)).getD v1 []) ((dpTotal (Lo n)).getD (Le n - v1) [])))).sum =
      ∑ v1 ∈ Finset.range (Le n + 1),
        sum2 (Le n) (Lo n) 0 (mul2 ((dpTotal (Le n)).getD v1 []) ((dpTotal (Lo n)).getD (Le n - v1) [])) := by
    rw [← List.sum_toFinset _ List.nodup_range]
    simp [List.toFinset_range]
  rw [hlist_sum]
  have hterm : ∀ v1 ∈ Finset.range (Le n + 1),
      sum2 (Le n) (Lo n) 0 (mul2 ((dpTotal (Le n)).getD v1 []) ((dpTotal (Lo n)).getD (Le n - v1) [])) =
        ∑ ke1 ∈ Finset.range (Le n + 1), ∑ ko1 ∈ Finset.range (Le n + 1),
          ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
            exactTotal (Le n) v1 ke1 ko1 * exactTotal (Lo n) (Le n - v1) ke2 ko2 *
              ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ) := by
    intro v1 _
    rw [sum2_mul2]
    have hinner : ∀ ke1 ko1,
        ∑ ke2 ∈ Finset.range ((dpTotal (Lo n)).getD (Le n - v1) []).length,
          ∑ ko2 ∈ Finset.range (((dpTotal (Lo n)).getD (Le n - v1) []).getD ke2 []).length,
            get2 ((dpTotal (Lo n)).getD (Le n - v1) []) ke2 ko2 *
              ((Le n - (0 + ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ) =
        ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
          exactTotal (Lo n) (Le n - v1) ke2 ko2 *
            ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ) := by
      intro ke1 ko1
      have h := sum_get2_ext ((dpTotal (Lo n)).getD (Le n - v1) []) (Lo n + 1) (Lo n + 1)
        (fun i j hij => by
          change get3 (dpTotal (Lo n)) (Le n - v1) i j = 0
          exact dpTotal_get3_eq_zero_of_gt (Lo n) (Le n - v1) i j (by omega))
        (fun ke2 ko2 => ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ))
      simp only [Nat.zero_add, ← mul_assoc] at h ⊢
      rw [h]
      apply Finset.sum_congr rfl; intro ke2 _
      apply Finset.sum_congr rfl; intro ko2 _
      change get3 (dpTotal (Lo n)) (Le n - v1) ke2 ko2 * _ * _ = _
      rw [dpTotal_correct]
    simp_rw [hinner]
    have houter := sum_get2_ext ((dpTotal (Le n)).getD v1 []) (Le n + 1) (Le n + 1)
      (fun i j hij => by
        change get3 (dpTotal (Le n)) v1 i j = 0
        exact dpTotal_get3_eq_zero_of_gt (Le n) v1 i j (by omega))
      (fun ke1 ko1 => ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
        exactTotal (Lo n) (Le n - v1) ke2 ko2 *
          ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ))
    rw [houter]
    apply Finset.sum_congr rfl; intro ke1 _
    apply Finset.sum_congr rfl; intro ko1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ke2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ko2 _
    change get3 (dpTotal (Le n)) v1 ke1 ko1 * _ = _
    rw [dpTotal_correct]
    ring
  rw [Finset.sum_congr rfl hterm]
  -- Expand exactTotal and swap sums back to ∑ sce, ∑ sco
  have hfib : ∀ (sce : PathCfg (Le n)) (sco : PathCfg (Lo n)),
      (if cfgVe sce + cfgVe sco = Le n then
        cfgWeight sce * cfgWeight sco *
          ((Le n - (cfgKe sce + cfgKe sco)).factorial : ℤ) *
          ((Lo n - (cfgKo sce + cfgKo sco)).factorial : ℤ)
      else 0) =
      ∑ v1 ∈ Finset.range (Le n + 1),
        ∑ ke1 ∈ Finset.range (Le n + 1), ∑ ko1 ∈ Finset.range (Le n + 1),
          ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
            (if cfgVe sce = v1 ∧ cfgKe sce = ke1 ∧ cfgKo sce = ko1 then cfgWeight sce else 0) *
            (if cfgVe sco = Le n - v1 ∧ cfgKe sco = ke2 ∧ cfgKo sco = ko2 then cfgWeight sco else 0) *
            ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ) := by
    intro sce sco
    have hve1_lt : cfgVe sce < Le n + 1 := by
      unfold cfgVe; have := Finset.card_filter_le (Finset.univ : Finset (Fin (Le n))) (fun i => !sce.1.2 i)
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    have hke1_lt : cfgKe sce < Le n + 1 := by
      unfold cfgKe cfgEdges; have := Finset.card_le_univ (sce.1.1.filter (fun e => sce.1.2 ⟨e.val, by omega⟩ == false))
      simp only [Fintype.card_fin] at this; omega
    have hko1_lt : cfgKo sce < Le n + 1 := by
      unfold cfgKo cfgEdges; have := Finset.card_le_univ (sce.1.1.filter (fun e => sce.1.2 ⟨e.val, by omega⟩ == true))
      simp only [Fintype.card_fin] at this; omega
    have hke2_lt : cfgKe sco < Lo n + 1 := by
      unfold cfgKe cfgEdges; have := Finset.card_le_univ (sco.1.1.filter (fun e => sco.1.2 ⟨e.val, by omega⟩ == false))
      simp only [Fintype.card_fin] at this; omega
    have hko2_lt : cfgKo sco < Lo n + 1 := by
      unfold cfgKo cfgEdges; have := Finset.card_le_univ (sco.1.1.filter (fun e => sco.1.2 ⟨e.val, by omega⟩ == true))
      simp only [Fintype.card_fin] at this; omega
    rw [Finset.sum_eq_single (cfgVe sce), Finset.sum_eq_single (cfgKe sce),
      Finset.sum_eq_single (cfgKo sce), Finset.sum_eq_single (cfgKe sco),
      Finset.sum_eq_single (cfgKo sco)]
    · simp only [eq_self_iff_true, true_and, and_true, ↓reduceIte]
      have hiff : cfgVe sco = Le n - cfgVe sce ↔ cfgVe sce + cfgVe sco = Le n := by omega
      by_cases hv : cfgVe sce + cfgVe sco = Le n
      · rw [if_pos hv, if_pos (hiff.mpr hv)]
      · rw [if_neg hv, if_neg (mt hiff.mp hv)]; ring
    · intro ko2 _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hko2_lt) hnot
    · intro ke2 _ hne; apply Finset.sum_eq_zero; intro ko2 _; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hke2_lt) hnot
    · intro ko1 _ hne; apply Finset.sum_eq_zero; intro ke2 _; apply Finset.sum_eq_zero; intro ko2 _; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hko1_lt) hnot
    · intro ke1 _ hne; apply Finset.sum_eq_zero; intro ko1 _; apply Finset.sum_eq_zero; intro ke2 _; apply Finset.sum_eq_zero; intro ko2 _; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hke1_lt) hnot
    · intro v1 _ hne; apply Finset.sum_eq_zero; intro ke1 _; apply Finset.sum_eq_zero; intro ko1 _; apply Finset.sum_eq_zero; intro ke2 _; apply Finset.sum_eq_zero; intro ko2 _; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hve1_lt) hnot
  simp_rw [hfib]
  -- Swap the 5 outer sums past ∑ sce, ∑ sco
  trans ∑ v1 ∈ Finset.range (Le n + 1),
    ∑ sce : PathCfg (Le n), ∑ sco : PathCfg (Lo n),
      ∑ ke1 ∈ Finset.range (Le n + 1), ∑ ko1 ∈ Finset.range (Le n + 1),
        ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
          (if cfgVe sce = v1 ∧ cfgKe sce = ke1 ∧ cfgKo sce = ko1 then cfgWeight sce else 0) *
          (if cfgVe sco = Le n - v1 ∧ cfgKe sco = ke2 ∧ cfgKo sco = ko2 then cfgWeight sco else 0) *
          ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ)
  · trans ∑ sce : PathCfg (Le n), ∑ v1 ∈ Finset.range (Le n + 1), ∑ sco : PathCfg (Lo n),
        ∑ ke1 ∈ Finset.range (Le n + 1), ∑ ko1 ∈ Finset.range (Le n + 1),
          ∑ ke2 ∈ Finset.range (Lo n + 1), ∑ ko2 ∈ Finset.range (Lo n + 1),
            (if cfgVe sce = v1 ∧ cfgKe sce = ke1 ∧ cfgKo sce = ko1 then cfgWeight sce else 0) *
            (if cfgVe sco = Le n - v1 ∧ cfgKe sco = ke2 ∧ cfgKo sco = ko2 then cfgWeight sco else 0) *
            ((Le n - (ke1 + ke2)).factorial : ℤ) * ((Lo n - (ko1 + ko2)).factorial : ℤ)
    · apply Finset.sum_congr rfl; intro sce _; exact Finset.sum_comm
    · exact Finset.sum_comm
  apply Finset.sum_congr rfl; intro v1 _
  refine (Finset.sum_congr rfl fun sce _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  apply Finset.sum_congr rfl; intro ke1 _
  refine (Finset.sum_congr rfl fun sce _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  apply Finset.sum_congr rfl; intro ko1 _
  refine (Finset.sum_congr rfl fun sce _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  apply Finset.sum_congr rfl; intro ke2 _
  refine (Finset.sum_congr rfl fun sce _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  apply Finset.sum_congr rfl; intro ko2 _
  unfold exactTotal
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro sce _
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

private def aTable : List ℤ := (List.range 34).map computeA

private lemma aTable_getD {m : ℕ} (hm : m < 34) : aTable.getD m 0 = (a m : ℤ) := by
  unfold aTable
  rw [List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_map, List.getElem_range]
  exact (a_eq_computeA m).symm

private def recSum (n : ℕ) : ℤ :=
  ((List.range 25).map (fun j => coefficient j n * aTable.getD (n + j) 0)).sum

private lemma recSum_eq (n : ℕ) (hn : n ≤ 9) :
    recSum n = ∑ j ∈ Finset.range 25, coefficient j n * (a (n + j) : ℤ) := by
  unfold recSum
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  apply Finset.sum_congr rfl; intro j hj
  rw [Finset.mem_range] at hj
  rw [aTable_getD (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_nine_ok :
    (List.range 9).all (fun idx => recSum (idx + 1) == 0) = true := by
  decide +kernel


end OMA.P_oeis_a110128_R1_H3

theorem OMA.solution : OMA.R_oeis_a110128_R1.H3 := by
  intro n hn1 hn9
  rw [← OMA.P_oeis_a110128_R1_H3.recSum_eq n hn9]
  have hall := OMA.P_oeis_a110128_R1_H3.all_nine_ok
  rw [List.all_eq_true] at hall
  have h := hall (n - 1) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq, show n - 1 + 1 = n by omega] at h
  exact h
