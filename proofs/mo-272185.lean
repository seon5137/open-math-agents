import OMAStatements.S_mo_272185
import Mathlib


open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_272185.main := fun n U Y h => by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, h, Matrix.one_mul, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
