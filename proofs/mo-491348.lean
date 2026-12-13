import OMAStatements.S_mo_491348
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491348.main := fun _ =>
  CategoryTheory.mono_iff_isIso_fst (CategoryTheory.Limits.limit.isLimit _)
