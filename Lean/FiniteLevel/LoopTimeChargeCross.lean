import LoopTimeChargeEven
import LoopTimeReflection
/-!
# Signed comparison with a bounded wall and two half-space factors
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable (c : Cut N)

def FarSide (f : Field N → ℂ) : Prop :=
  ∀ B U V, f (c.paste B U V) = f (c.paste B V V)

def OnWall (f : Field N → ℂ) : Prop :=
  ∀ B U V, f (c.paste B U V) = f B

def weighted (β : ℝ) (f : Field N → ℂ) (U : Field N) :=
  (Torus.gauge β U:ℂ) * f U

def square (f : Field N → ℂ) (U : Field N) := f U * conj (f (c.mirror U))

lemma weighted_cont (β : ℝ) {f : Field N → ℂ} (h : Continuous f) :
    Continuous (weighted β f) := (Complex.continuous_ofReal.comp (gauge_continuous β)).mul h

lemma square_cont {f : Field N → ℂ} (h : Continuous f) :
    Continuous (square c f) := h.mul (Complex.continuous_conj.comp (h.comp c.mirror_cont))

lemma weighted_eq (β : ℝ) (k : ℤ) (f : Field N → ℂ) :
    integralC k (weighted β f) = ∫ U, density β k U * f U ∂prior N := by
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  unfold density weighted
  ring

lemma crossing (β : ℝ) (k : ℤ) {f g b : Field N → ℂ}
    (h : Continuous f) (u : Continuous g) (v : Continuous b)
    (n : NearSide c f) (r : FarSide c g) (s : OnWall c b) (a : ∀ U, ‖b U‖ ≤ 1) :
    2 * ‖integralC k (weighted β (fun U => b U * (f U * g U)))‖ ≤
      ‖integralC k (weighted β (square c f))‖ + ‖integralC k (weighted β (square c g))‖ := by
  refine c.comparisonC k (weighted_cont β (v.mul (h.mul u)))
    (weighted_cont β (square_cont c h)) (weighted_cont β (square_cont c u)) fun B => ?_
  let R (U : Field N) := (c.halfWeight true (boltzmann β) (fun _ => true) B U:ℂ)
  have d : Continuous R := Complex.continuous_ofReal.comp (c.half_cont true (bcont β) _ B)
  have y := c.paste_cont (B:=fun _ : Field N => B) continuous_const continuous_id continuous_id
  refine ⟨fun U => R U * f (c.paste B U U),fun V => R V * conj (g (c.paste B V V)),
    c.seamWeight β B * b B,c.seamWeight β B,
    d.mul (h.comp y),d.mul (Complex.continuous_conj.comp (u.comp y)),?_,?_,?_,?_⟩
  · have z : 0 ≤ c.seamWeight β B :=
      c.boundary_nn true (a:=boltzmann β) (fun _ => (Real.exp_pos _).le) _ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z]
    exact mul_le_of_le_one_right z (a B)
  · intro U V
    rw [weighted,gauge_split,s,n,r]
    simp only [R,map_mul,Complex.ofReal_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  · intro U V
    rw [weighted,gauge_split,square,c.paste_swap,n,n B V U]
    simp only [R,map_mul,Complex.ofReal_mul,Complex.conj_ofReal]
    ring
  · intro U V
    rw [weighted,gauge_split,square,c.paste_swap,r,r B V U]
    simp only [R,map_mul,Complex.ofReal_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring

end Charge

#print axioms Charge.weighted_cont
#print axioms Charge.square_cont
#print axioms Charge.weighted_eq
#print axioms Charge.crossing

end YMCS.Torus.WilsonLoop.Time
