import SweepChi
/-!
# The conditional projection preserves additive constants and realizes its own correlation
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Sweep
open Jump Jump.Exchange Variance
variable (B C : Blocks Unit X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ} {f g : X → ℂ}
variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

omit [T2Space X] [SecondCountableTopology X] in
theorem avg_shift (cf : Continuous f) (q : ℂ) :
    avg B ν w (off f q) = off (avg B ν w f) q := by
  funext x
  let h := fun y => (B.move () (x,y)).1
  have u : Continuous h := ((B.cont ()).comp (continuous_const.prodMk continuous_id)).fst
  have i : Integrable (fun y => (w (h y) : ℂ) * f (h y)) ν :=
    ((Complex.continuous_ofReal.comp (cw.comp u)).mul (cf.comp u)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have j : Integrable (fun y => (w (h y) : ℂ) * q) ν :=
    ((Complex.continuous_ofReal.comp (cw.comp u)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have nz := Complex.ofReal_ne_zero.mpr (B.norm_pos cw p z () x).ne'
  simp only [avg,Blocks.conditionalMean,off,mul_sub]
  unfold h at i j
  rw [integral_sub i j,integral_mul_const,integral_complex_ofReal,sub_div]
  congr 1
  exact mul_div_cancel_left₀ _ nz

theorem projection (a : Valid B ν) (cf : Continuous f) :
    bilinear ν w (avg B ν w f) f = ∫ x, w x * ‖avg B ν w f x‖^2 ∂ν := by
  let g := avg B ν w f
  have cg : Continuous g := smooth B cw p z cf
  have t : bilinear ν w g (fun x => f x - g x) = 0 := orthogonal B cw p z a cf
  have q (x) : w x * realPair (g x) (f x - g x) =
      w x * realPair (g x) (f x) - w x * ‖g x‖^2 := by
    rw [realPair,map_sub,mul_sub,Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,
      Complex.sq_norm,mul_sub,realPair]
  have i : Integrable (fun x => w x * realPair (g x) (f x)) ν := continuous_int (cw.mul (pair_cont cg cf))
  have j : Integrable (fun x => w x * ‖g x‖^2) ν := continuous_int (cw.mul (cg.norm.pow 2))
  simp only [bilinear,q,integral_sub i j] at t
  exact sub_eq_zero.mp t

end Sweep

#print axioms Sweep.avg_shift
#print axioms Sweep.projection

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
