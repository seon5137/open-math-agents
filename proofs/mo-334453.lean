import OMAStatements.S_mo_334453
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_334453.main := fun across ⟨v, hv, h⟩ => by
  rcases h 0 1 (by decide) with h1 | h1 <;> rcases h 0 2 (by decide) with h2 | h2 <;> rcases h 0 3 (by decide) with h3 | h3 <;>
    rcases h 1 2 (by decide) with h4 | h4 <;> rcases h 1 3 (by decide) with h5 | h5 <;> rcases h 2 3 (by decide) with h6 | h6 <;>
    simp_all [hv.eq_iff]
