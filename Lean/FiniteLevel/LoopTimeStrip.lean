import LoopTimeLinear
/-!
# Signed finite propagation for a squared difference with arbitrary spectator layers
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

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

def Strip (A B : Layer N 2) (d : ℝ) (q : Weight N) : Prop :=
  ∀ U, q U ≠ 0 → ‖A.fn U - B.fn U‖ ≤ d

def component (A B : Layer N 2) (d : ℝ) (b : Bool) (L : List (Layer N 2)) :=
  increment (readout d b A) (readout d b B) (window d b A :: L)

lemma component_eval (A B : Layer N 2) (d : ℝ) (b : Bool)
    (L : List (Layer N 2)) (U : Field N) :
    component A B d b L U =
      (↑(gate d b (A.fn U).re * (chart d b (A.fn U).re - chart d b (B.fn U).re)^2) : ℂ) *
        Layer.eval L U := by
  simp only [component,increment,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    ContinuousMap.sub_apply,scalar,data,ContinuousMap.coe_mk,readout,lift,
    Layer.cons,window,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub]
  ring

variable {A B : Layer N 2} {d R : ℝ} {q : Weight N}

lemma two_charts (p : 0 < d) (h : Strip A B d q)
    (a : ∀ U, conj (A.fn U) = A.fn U) (b : ∀ U, conj (B.fn U) = B.fn U)
    (L : List (Layer N 2)) : increment A B L * q =
      ((↑((6*d)^2:ℝ):ℂ) • (component A B d false L * q + component A B d true L * q)) := by
  apply ContinuousMap.ext
  intro U
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    component_eval,smul_eq_mul]
  by_cases e : q U = 0
  · simp [e]
  have u := (Complex.abs_re_le_norm _).trans (h U e)
  rw [Complex.sub_re] at u
  have k := congrArg Complex.ofReal (recover p u)
  rw [Complex.ofReal_pow,Complex.ofReal_sub,Complex.conj_eq_iff_re.mp (a U),
    Complex.conj_eq_iff_re.mp (b U),Complex.ofReal_mul,Complex.ofReal_add] at k
  change (A.fn U-B.fn U)^2 * Layer.eval L U * q U = _
  rw [k]
  simp only [chart,gate,if_true,Bool.false_eq_true,if_false,add_zero]
  ring

theorem thin (p : 0 < d) (h : Strip A B d q)
    (a : ∀ U, conj (A.fn U) = A.fn U) (b : ∀ U, conj (B.fn U) = B.fn U)
    (c : Controlled β k R q) (L : List (Layer N 2)) :
    ‖mean β k (increment A B L * q)‖ ≤ 288 * d^2 * R := by
  have v (e : Bool) : ‖mean β k (component A B d e L * q)‖ ≤ 4*R :=
    c.square _ _ _
  rw [two_charts p h a b L,map_smul,map_add,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (v false) (v true))) (sq_nonneg _)).trans_eq
      (by ring)

end Ribbon

#print axioms Ribbon.component_eval
#print axioms Ribbon.two_charts
#print axioms Ribbon.thin

end YMCS.Torus.WilsonLoop.Time
