import SchurHighLift
/-!
# The Wilson Hessian is exactly the unnormalized curl pairing on the cube
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}

lemma bare_vector (A : Config L) (i : Axis) (x : Point L) (a b : Axis) :
    YMCS.TreeQuotient.curl (Prediction.d (cube L)) (angle (M:=cube L) A i) x a b =
      Complex.ofReal (face (A i) x a b) := by
  simp only [YMCS.TreeQuotient.curl,angle,face,Complex.ofReal_sub,Complex.ofReal_add]
  rfl

lemma bare_faces (A : Config L) (i : Axis) :
    Schur.faces (angle (M:=cube L) A i) = Fourier.energy (A i) (A i) := by
  simp only [Schur.faces, Fourier.energy, bare_vector, Complex.normSq_ofReal]
  rw [sum_comm (s:=univ) (f:=fun x a => ∑ b, face (A i) x a b * face (A i) x a b)]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

theorem bare_diagonal (hb : 0 ≤ β) (A : Config L) :
    metric β (Schur.wilson (cube L)) A A = β * form A A := by
  rw [metric_self (Schur.wilson_pos (cube L)),form,mul_sum]
  exact sum_congr rfl fun i _ => by rw [Schur.wilson_value hb, bare_faces]

theorem curl_energy (L : ℕ+) : Energy (form (L:=L)) := by
  constructor
  · intro a b
    simp only [form, Fourier.energy]
    refine sum_congr rfl fun _ _ => ?_
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  intro a b c
  simp only [form, Fourier.energy, ← sum_add_distrib, ← add_div]
  refine sum_congr rfl fun _ _ => ?_
  congr 1
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [face,Pi.add_apply]
  ring

theorem bare_metric (hb : 0 ≤ β) (A B : Config L) :
    metric β (Schur.wilson (cube L)) A B = β * form A B := by
  have e := bare_diagonal hb (A+B)
  rw [(metric_energy (Schur.wilson_pos (cube L))).expand, (curl_energy L).expand,
    bare_diagonal hb, bare_diagonal hb] at e
  linarith only [e]

#print axioms bare_vector
#print axioms bare_faces
#print axioms bare_diagonal
#print axioms curl_energy
#print axioms bare_metric

end YMCS.Curvature.Block
