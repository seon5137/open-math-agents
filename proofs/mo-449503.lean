import OMAStatements.S_mo_449503
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449503.main) := fun ⟨I, _, h⟩ => absurd (Int.associated_iff_natAbs.1 (Ideal.span_singleton_eq_span_singleton.1
  ((h _ ⟨⟨{2}, by simp⟩, le_rfl, fun _ _ => id⟩).trans (h (Ideal.span {4}) ⟨⟨{4}, by simp⟩, Ideal.span_singleton_le_span_singleton.2 (by decide),
    fun P hP hle => (Ideal.span_singleton_le_iff_mem _).2 <| hP.mem_of_pow_mem 2 <| by simpa using hle (Ideal.mem_span_singleton_self 4)⟩).symm))) (by decide)
