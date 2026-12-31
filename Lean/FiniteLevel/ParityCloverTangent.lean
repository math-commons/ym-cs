import ParityWilsonPath
import TorusObservables
/-!
# Linearization of all four oriented clover leaves

The two transport links at the base of a leaf cancel to first order.
The plaquette is based at the shifted lower corner used by the regulator.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
variable {N : Shape} {U : ℝ → Field N} {A : Fields N}

def lie : (Axis → ℝ) →ₗ[ℝ] Torus.Block where
  toFun := algebra
  map_add' x y := Colour.plus (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  map_smul' r x := Colour.times r (WithLp.toLp 2 x)

def petal (A : Fields N) (x : Site N) (i j : Axis) : Axis → ℝ := fun c =>
  A c x i + A c (step x i) j - A c (step x j) i - A c x j

def flux (A : Fields N) (x : Site N) (i : Axis) : Axis → ℝ :=
  (4 : ℝ)⁻¹ • ∑ s : Bool, ∑ t : Bool,
    petal A (back (back x (i+2) t) (i+1) s) (i+1) (i+2)

theorem path_tangent (A : Fields N) :
    atIdentity (Wilson.path A) (vel (asSpace A)) := by
  intro e
  exact Colour.move_jet (WithLp.toLp 2 (asSpace A e))

lemma loop_lie (A : Fields N) (x : Site N) (i j : Axis) :
    loopAngle (vel (asSpace A)) x i j = lie (petal A x i j) := by
  change _ = lie (asSpace A (x,i) + asSpace A (step x i,j) -
    asSpace A (step x j,i) - asSpace A (x,j))
  rw [map_sub,map_sub,map_add,sub_eq_add_neg,sub_eq_add_neg]
  rfl

variable (p : atIdentity U (vel (asSpace A)))
include p

lemma path_leg (x : Site N) (i : Axis) (s : Bool) :
    ∃ v, Prediction.Jet (fun t => (Torus.path (U t) x i s).val) v := by
  cases s
  · exact ⟨0,rfl,fun _ _ => hasDerivAt_const _ _⟩
  exact ⟨_,Prediction.inverse (p (back x i true,i))⟩

theorem leaf_tangent (x : Site N) (i j : Axis) (s t : Bool) :
    Prediction.Jet (fun r => (leaf (U r) x i j s t).val)
      (lie (petal A (back (back x j t) i s) i j)) := by
  obtain ⟨a,h⟩ := path_leg p x j t
  obtain ⟨b,k⟩ := path_leg p (back x j t) i s
  let g := fun r => Torus.path (U r) x j t * Torus.path (U r) (back x j t) i s
  have e : Prediction.Jet (fun r => (g r).val) (a+b) := Prediction.prod h k
  have d := Prediction.prod (Prediction.prod e (loop_jet p (back (back x j t) i s) i j))
    (Prediction.inverse e)
  rw [loop_lie,add_comm (a+b),add_assoc,add_neg_cancel,add_zero] at d
  exact d

lemma leaf_limit (x : Site N) (i j : Axis) (s t : Bool) (u v : Torus.Color) :
    Tendsto (fun r : ℝ => leafSine (leaf (U r) x i j s t) u v / (r:ℂ)) (𝓝[≠] 0)
      (𝓝 (2 * lie (petal A (back (back x j t) i s) i j) u v)) := by
  have a := leaf_tangent p x i j s t
  have b := Prediction.inverse a
  have d := hasDerivAt_iff_tendsto_slope_zero.mp ((a.2 u v).sub (b.2 u v))
  simpa only [Function.comp_apply,Pi.sub_apply,zero_add,a.1,b.1,sub_self,sub_zero,
    Matrix.neg_apply,sub_neg_eq_add,← two_mul,Complex.real_smul,Complex.ofReal_inv,
    div_eq_inv_mul,leafSine,Matrix.sub_apply] using d

#print axioms path_tangent
#print axioms leaf_tangent
#print axioms leaf_limit
end YMCS.Curvature.Block.Clover
end
