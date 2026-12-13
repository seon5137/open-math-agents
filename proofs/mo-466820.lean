import OMAStatements.S_mo_466820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466820.main := fun X => ⟨fun h => ⟨X 1, fun t ht => by
    have hY x (hx : 0 < x) : HasDerivAt (fun t => t * X t) 0 x :=
      ((hasDerivAt_id' x).mul (h x hx)).congr_deriv (by linear_combination -X x * mul_inv_cancel₀ hx.ne')
    rw [eq_div_iff ht.ne']
    linear_combination isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hY x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hY x hx).deriv) ht (Set.mem_Ioi.2 one_pos)⟩,
  fun ⟨c, hc⟩ t ht => (((hasDerivAt_inv ht.ne').const_mul c).congr_deriv (by rw [hc t ht]; ring)).congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono fun s hs => by simp [hc s hs, div_eq_mul_inv])⟩
