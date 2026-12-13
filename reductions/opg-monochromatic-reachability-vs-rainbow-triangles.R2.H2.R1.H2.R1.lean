import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R1 of step opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2
-- Credit: @seon5137

/-!
# Shen's case split off, and the minimal-counterexample core

Call a set of three vertices rainbow if its three arcs have three different colours; the
three arcs form either a directed (cyclic) triangle or a transitive one.

* `H1` is Shen Minggang's theorem for three colours (On monochromatic paths in m-coloured
  tournaments, J. Combin. Theory Ser. B 45 (1988) 108–111), stated with sources instead of
  sinks: if no three vertices are rainbow, some vertex reaches every other vertex by a
  monochromatic path. It contains the two-colour theorem of Sands, Sauer and Woodrow.
  Proof sketch, extending the merged two-colour step `R2.H2.R1.H1`: in a smallest
  counterexample let `s v` be a source of the tournament minus `v`; then `v → s v` and `s v`
  does not reach `v`. With `w = s v` and `u = s w`, `u` reaches `v` avoiding `w` by a path of
  some colour `c ≠ col w u`. Along this path every arc between `w` and a path vertex has
  colour `col w u`: a non-rainbow triple `{w, y, x}` with `y → x` of colour `c` forces it,
  because colour `c` on the arc between `w` and `x` would let `u` reach `w` or `w` reach `v`.
  At the end of the path this gives `col v w = col w u`, so every orbit of `s` is
  monochromatic; an orbit repeats, and then `s v` reaches `v`, a contradiction.
* `H2` is the open core: a tournament with no rainbow directed triangle, with a rainbow
  transitive triangle and no vertex dominating all others, in which every vertex-deleted
  subtournament already has a monochromatic source (the induction hypothesis), has a
  monochromatic source.

`main` proves the full Sands–Sauer–Woodrow statement for every tournament by strong
induction on the number of vertices, and so in particular this step.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-- Shen's case: no rainbow directed triangle and no rainbow transitive triangle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
        col a b ≠ col b c ∧ col b c ≠ col a c ∧ col a b ≠ col a c) →
    ∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w

/-- The open core in minimal-counterexample form: a rainbow transitive triangle, no rainbow
directed triangle, no dominating vertex, and a monochromatic source in every vertex-deleted
subtournament (paths avoiding the deleted vertex). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
        col a b ≠ col b c ∧ col b c ≠ col a c ∧ col a b ≠ col a c) →
    (¬ ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w) →
    (∀ v : V, ∃ s : V, s ≠ v ∧ ∀ w : V, w ≠ v → w ≠ s → ∃ k : Fin 3,
        Relation.TransGen (fun x y => x ≠ v ∧ y ≠ v ∧ G.Adj x y ∧ col x y = k) s w) →
    ∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1.H2 := by
  intro h1 h2
  classical
  -- The full statement for tournaments without a rainbow directed triangle, by strong
  -- induction on the number of vertices.
  have root : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (G : Digraph V) (col : V → V → Fin 3), IsTournament G →
      (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) →
      ∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ _ hn G col hT hcyc
      by_cases htr : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
          col a b ≠ col b c ∧ col b c ≠ col a c ∧ col a b ≠ col a c
      · by_cases hdom : ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w
        · obtain ⟨v, hv⟩ := hdom
          exact ⟨v, fun w hw => ⟨col v w, Relation.TransGen.single ⟨hv w hw, rfl⟩⟩⟩
        · refine h2 V G col hT hcyc htr hdom ?_
          intro v
          obtain ⟨a, b, -, hab, -, -, -, -, -⟩ := htr
          have hne : a ≠ b := fun h => hT.1 a (h ▸ hab)
          obtain ⟨z, hz⟩ : ∃ z : V, z ≠ v := by
            by_cases hav : a = v
            · exact ⟨b, fun h => hne (hav.trans h.symm)⟩
            · exact ⟨a, hav⟩
          let : Nonempty {x : V // x ≠ v} := ⟨⟨z, hz⟩⟩
          let D : Digraph {x : V // x ≠ v} := ⟨fun x y => G.Adj x.val y.val⟩
          let dc : {x : V // x ≠ v} → {x : V // x ≠ v} → Fin 3 := fun x y => col x.val y.val
          have hDT : IsTournament D := by
            refine ⟨fun x => hT.1 x.val, fun x y hxy => ?_⟩
            exact hT.2 x.val y.val (fun h => hxy (Subtype.ext h))
          have hDR : ¬ ∃ a b c, D.Adj a b ∧ D.Adj b c ∧ D.Adj c a ∧
              dc a b ≠ dc b c ∧ dc b c ≠ dc c a ∧ dc a b ≠ dc c a := by
            rintro ⟨a, b, c, h₁, h₂, h₃, h₄, h₅, h₆⟩
            exact hcyc ⟨a.val, b.val, c.val, h₁, h₂, h₃, h₄, h₅, h₆⟩
          have hlt : Fintype.card {x : V // x ≠ v} < n :=
            hn ▸ Fintype.card_subtype_lt (p := fun x => x ≠ v) (x := v) (not_not_intro rfl)
          obtain ⟨s, hs⟩ := ih _ hlt _ rfl D dc hDT hDR
          refine ⟨s.val, s.property, fun w hwv hws => ?_⟩
          obtain ⟨k, hk⟩ := hs ⟨w, hwv⟩ (fun h => hws (congrArg Subtype.val h))
          exact ⟨k, Relation.TransGen.lift
            (r := fun x y : {x : V // x ≠ v} => D.Adj x y ∧ dc x y = k)
            (p := fun x y : V => x ≠ v ∧ y ≠ v ∧ G.Adj x y ∧ col x y = k)
            Subtype.val (fun x y h => ⟨x.property, y.property, h.1, h.2⟩) s ⟨w, hwv⟩ hk⟩
      · exact h1 V G col hT hcyc htr
  intro V _ _ G col _ hT _ _
  by_cases hcyc : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a
  · exact Or.inl hcyc
  · exact Or.inr (root _ V rfl G col hT hcyc)

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R1
