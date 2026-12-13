import OMAStatements.S_mo_352463
import Mathlib


open QuotientGroup in
theorem OMA.solution : type_of% @OMA.S_mo_352463.main := fun Z _ X Y _ _ _ => by
  have e (A B : Subgroup Z) [A.Normal] : B.map (mk' A) = (A ⊔ B).map (mk' A) := by rw [Subgroup.map_sup, map_mk'_self, bot_sup_eq]
  exact ⟨(quotientMulEquivOfEq (e X Y)).trans ((quotientQuotientEquivQuotient X (X ⊔ Y) le_sup_left).trans ((quotientMulEquivOfEq (sup_comm X Y)).trans
    ((quotientQuotientEquivQuotient Y (Y ⊔ X) le_sup_left).symm.trans (quotientMulEquivOfEq (e Y X)).symm)))⟩
