import OMAStatements.S_mo_406700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406700.main := fun ι ev f => ⟨fun a ha => by
  have h r : ev (f (ι r)) = r := RingHom.congr_fun (Subsingleton.elim ((ev.comp f).comp ι) (.id ℝ)) r
  refine isUnit_of_mul_isUnit_left ((IsLocalRing.isUnit_or_isUnit_one_sub_self (a * ι (ev (f a))⁻¹)).resolve_right fun hu => ?_)
  simpa [h, (ha.map ev).ne_zero] using hu.map (ev.comp f)⟩
