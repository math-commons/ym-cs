import SchurLinear
/-!
# A Euclidean realization of every positive Schur energy including singular directions
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.FourierMinimum
variable {M : Shape} {β : ℝ} {C : Schur.Cov M}

abbrev Ambient (M : Shape) := EuclideanSpace ℂ (Axis × Mode M × Axis)

def feature (β : ℝ) (C : Schur.Cov M) : Fields M →ₗ[ℝ] Ambient M where
  toFun x := WithLp.toLp 2 fun i =>
    (Real.sqrt (C i.2.1 i.2.2):ℂ) * responseMap β C i.1 x i.2.1 i.2.2
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' r x := by
    ext i
    simp [Complex.real_smul]
    ring

lemma feature_apply (x : Fields M) (i : Axis) (p : Mode M) (a : Axis) :
    feature β C x (i,p,a) =
      (Real.sqrt (C p a):ℂ) * Schur.current C (normalized β (angle x i)) p a := rfl

lemma feature_factor {r : ℝ} (p : 0 ≤ r) (x y : ℂ) :
    ((Real.sqrt r:ℂ) * y * conj ((Real.sqrt r:ℂ) * x)).re = r * (x * conj y).re := by
  rw [map_mul, Complex.conj_ofReal]
  have e : (Real.sqrt r:ℂ) * y * ((Real.sqrt r:ℂ) * conj x) = r * (y * conj x) := by
    rw [show (Real.sqrt r:ℂ) * y * ((Real.sqrt r:ℂ) * conj x) =
      ((Real.sqrt r:ℂ)*(Real.sqrt r:ℂ)) * (y * conj x) by ring,
      ← Complex.ofReal_mul, ← sq, Real.sq_sqrt p]
  rw [e,Complex.re_ofReal_mul]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem feature_metric (p : Schur.Positive C) (x y : Fields M) :
    ⟪feature β C x,feature β C y⟫ = metric β C x y := by
  have g (u v : ℂ) : ⟪u,v⟫ = (v * conj u).re := real_inner_eq_re_inner ℂ u v
  rw [PiLp.inner_apply]
  simp only [Fintype.sum_prod_type,feature_apply,g,metric]
  refine sum_congr rfl fun i _ => ?_
  rw [Schur.dual p _ (Schur.horizontal p _)]
  exact sum_congr rfl fun z _ => sum_congr rfl fun a _ => feature_factor (p z a).le _ _

#print axioms feature_apply
#print axioms feature_factor
#print axioms feature_metric

end YMCS.Curvature.Block
