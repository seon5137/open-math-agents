import OMAStatements.S_arxiv_2111_05698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := fun k t u v => ⟨fun ⟨σ, hσ⟩ i j => by simp [← hσ], fun h => by
  classical
  let e := (Setoid.quotientKerEquivRange u).symm.trans ((Quotient.congrRight h).trans (Setoid.quotientKerEquivRange v))
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩, show (⟨u i, i, rfl⟩ : Set.range u) = Setoid.quotientKerEquivRange u ⟦i⟧ from rfl]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl⟩
