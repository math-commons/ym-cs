import SchurWhitening
import StationaryHessian
/-!
# The real three-color pairing for the Wilson Schur history
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells
open YMCS.TreeQuotient
variable {M : Shape} {l : ℕ+} {β τ : ℝ}

abbrev Fields (M : Shape) := Axis → Site M → Axis → ℝ

def angle (A : Fields M) (i : Axis) : Angle M := fun x j => (A i x j : ℂ)

lemma angle_add (A B : Fields M) (i : Axis) : angle (A+B) i = angle A i + angle B i := by
  funext x j
  simp [angle]

@[simp] lemma angle_zero (i : Axis) : angle (0 : Fields M) i = 0 := by
  funext x j
  simp [angle]

lemma angle_real (A : Fields M) (i : Axis) : Schur.RealField (angle A i) := by
  funext x j
  simp [Schur.re, angle]

def metric (β : ℝ) (C : Schur.Cov M) (A B : Fields M) : ℝ :=
  ∑ i, Schur.pair (normalized β (angle A i)) (Schur.current C (normalized β (angle B i)))

variable {C : Schur.Cov M}

lemma metric_energy (p : Schur.Positive C) : Energy (metric β C) := by
  constructor
  · intro a b
    refine sum_congr rfl fun i _ => ?_
    rw [Schur.dual p _ (Schur.horizontal p _),Schur.dual p _ (Schur.horizontal p _)]
    refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  intro a b c
  simp only [metric, angle_add, Schur.add, Schur.pair, Pi.add_apply, add_mul,
    Complex.add_re, sum_add_distrib]

theorem metric_self (p : Schur.Positive C) (A : Fields M) :
    metric β C A A = ∑ i, Schur.value β C (angle A i) := by
  exact sum_congr rfl fun _ _ => Schur.self p _

theorem metric_nn (p : Schur.Positive C) (A : Fields M) : 0 ≤ metric β C A A := by
  rw [metric_self p]
  exact sum_nonneg fun _ _ => Schur.cost_nonneg p _

theorem metric_same (p : Schur.Positive C) {A B : Fields M}
    (e : ∀ i, curl (Prediction.d M) (angle A i) = curl (Prediction.d M) (angle B i)) :
    Same (metric β C) A B := by
  intro u
  refine sum_congr rfl fun i _ => ?_
  rw [Schur.same_faces p β (e i)]

#print axioms angle_add
#print axioms angle_zero
#print axioms angle_real
#print axioms metric_energy
#print axioms metric_self
#print axioms metric_nn
#print axioms metric_same

end YMCS.Curvature.Block
