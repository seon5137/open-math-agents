import OMAStatements.S_mo_319506
import Mathlib

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_319506.main := fun ⟨m, p, w, h⟩ => by
  have hf : ContDiff ℝ ∞ fun x => ∏ i, (x - p i) ^ 2 := contDiff_prod fun i _ => (contDiff_id.sub contDiff_const).pow 2
  obtain ⟨c, hc, hcn⟩ := (Set.Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finite (Set.finite_range p)
  exact ((intervalIntegral.integral_pos zero_lt_one hf.continuous.continuousOn (fun x _ => by positivity)
    ⟨c, hc, Finset.prod_pos fun i _ => sq_pos_of_ne_zero (sub_ne_zero.2 fun h0 => hcn ⟨i, h0.symm⟩)⟩).trans_eq
    ((h _ hf).trans (Finset.sum_eq_zero fun i _ => by simp [Finset.prod_eq_zero (Finset.mem_univ i)]))).false
