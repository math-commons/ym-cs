import ParityMaxwellInversion
import ParityBareNumerator
import ParityClover
/-!
# Tensor observables of the joint curl law

An inversion about p/2 sends the clover at x to the clover at p-x.
It interchanges the four shifted lower corners in pairs.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus hiding face
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open Matching
variable {L : ℕ+}
open YMCS.Torus.ParityClover

def component (x : Point L) (i c : Axis) : Flux L →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun J => fieldOf J c x i
    map_add' := by intro u v; simp [fieldOf,sum_add_distrib,add_div]
    map_smul' := by
      intro r u
      simp [fieldOf,← Finset.mul_sum,mul_div_assoc] }

def tensor (x : Point L) (e : Label) (J : Flux L) : ℝ :=
  ∑ c, fieldOf J c x e.val.1 * fieldOf J c x e.val.2

lemma tensor_poly (x : Point L) (e : Label) : Poly (tensor x e) :=
  Poly.sum univ _ (fun c _ =>
    (Poly.lin (component x e.val.1 c)).mul (Poly.lin (component x e.val.2 c)))

lemma flux_eq (A : Config L) (x : Point L) (i c : Axis) :
    flux (N:=cube L) A x i c = fieldOf (curvature L A) c x i := by
  simp only [flux,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,fieldOf,div_eq_inv_mul]
  rfl

def mark (x : Point L) (e : Label) (A : Config L) := leading (N:=cube L) A x e

theorem mark_eq (x : Point L) (e : Label) (A : Config L) :
    mark x e A = tensor x e (curvature L A) := by
  simp only [mark,leading,flux_eq,tensor]

theorem mark_poly (x : Point L) (e : Label) : Poly (mark x e) := by
  rw [show mark x e = fun A => tensor x e (curvature L A) from funext (mark_eq x e)]
  exact (tensor_poly x e).pull _

theorem mark_shear (x : Point L) (A : Config L) : mark x shear A = stress A x := by
  rw [mark_eq]
  rfl

lemma corner (p x : Point L) (i j : Axis) (s t : Bool) :
    p - back (back x j t) i s - stepVec L i - stepVec L j =
      back (back (p-x) j (!t)) i (!s) := by
  cases s <;> cases t <;> simp [back,stepVec] <;> abel

lemma field_reflect (p x : Point L) (A : Config L) (c i : Axis) :
    fieldOf (curvature L (reflect p A)) c x i = fieldOf (curvature L A) c (p-x) i := by
  unfold fieldOf
  have e (A : Config L) (a b : Axis) (y : Point L) :
      curvature L A c y a b = face (A c) y a b := rfl
  simp only [e,face_reflect,corner,Fintype.sum_bool,Bool.not_false,Bool.not_true]
  ring

theorem mark_reflect (p x : Point L) (A : Config L) (e : Label) :
    mark x e (reflect p A) = mark (p-x) e A := by
  simp only [mark_eq,tensor,field_reflect]

#print axioms tensor_poly
#print axioms mark_eq
#print axioms mark_poly
#print axioms mark_shear
#print axioms mark_reflect
end YMCS.Curvature.Block.Clover
end
