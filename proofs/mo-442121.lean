import OMAStatements.S_mo_442121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442121.main := fun K _ A _ _ _ _ =>
  have : IsArtinianRing A := .of_finite K A
  have := Finite.of_injective (fun (φ : A →ₐ[K] A) (p : PrimeSpectrum A) => (Ideal.Quotient.mkₐ K p.asIdeal).comp φ) fun φ ψ h => AlgHom.ext fun x =>
    sub_eq_zero.1 <| IsReduced.eq_zero _ <| nilpotent_iff_mem_prime.2 fun J hJ => Ideal.Quotient.eq.1 (DFunLike.congr_fun (congr_fun h ⟨J, hJ⟩) x)
  inferInstance
