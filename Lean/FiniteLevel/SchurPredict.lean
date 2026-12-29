import SchurTree
/-!
# The full tree prediction and its spatial penalty on the real link space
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

lemma full_add (u v : Angle (fine l M)) :
    (grid l M).full (u+v) = (grid l M).full u + (grid l M).full v := by
  funext x i
  simp only [Grid.full, path_add, Pi.add_apply, mul_add, sum_add_distrib]

def predict (l : ℕ+) (M : Shape) : Fields (fine l M) →+ Fields M :=
  AddMonoidHom.mk' (fun A c x i => ((grid l M).full (angle A c) x i).re) (by
    intro a b
    funext c x i
    rw [angle_add,full_add]
    rfl)

lemma predict_angle (A : Fields (fine l M)) (c : Axis) :
    angle (predict l M A) c = (grid l M).full (angle A c) := by
  change Schur.re ((grid l M).full (angle A c)) = _
  rw [← Schur.full_re, show Schur.re (angle A c) = _ from angle_real A c]

lemma angle_sub (A B : Fields M) (i : Axis) : angle (A-B) i = angle A i - angle B i := by
  funext x j
  simp [angle]

def penalty (t : ℝ) (A B : Fields M) := ∑ c, t * ∑ i, ∑ x, A c x i * B c x i

theorem penalty_energy (t : ℝ) : Energy (penalty (M:=M) t) := by
  constructor
  · intro A B
    simp only [penalty]
    exact sum_congr rfl fun c _ => congrArg (t*·) (sum_congr rfl fun i _ =>
      sum_congr rfl fun x _ => mul_comm _ _)
  intro A B C
  simp only [penalty, Pi.add_apply, add_mul, mul_add, sum_add_distrib]

lemma penalty_self (t : ℝ) (A : Fields M) :
    penalty t A A = ∑ c, t * Schur.links (angle A c) := by
  simp only [penalty, Schur.links, angle, Complex.normSq_ofReal]

def joined (l : ℕ+) (M : Shape) (β τ : ℝ) (C : Schur.Cov (fine l M))
    (v : Fields M) (u : Fields (fine l M)) :=
  ∑ i, Schur.block β τ C (angle v i) (angle u i)

theorem joined_eq {C : Schur.Cov (fine l M)} (p : Schur.Positive C)
    (v : Fields M) (u : Fields (fine l M)) :
    joined l M β τ C v u = metric β C u u +
      penalty (β/l.val/τ) (v-predict l M u) (v-predict l M u) := by
  rw [metric_self p,penalty_self,joined]
  simp only [angle_sub,predict_angle,Schur.block,sum_add_distrib]

#print axioms full_add
#print axioms predict_angle
#print axioms angle_sub
#print axioms penalty_energy
#print axioms penalty_self
#print axioms joined_eq

end YMCS.Curvature.Block
