import SweepShift
/-!
# The crossed marginal makes observables on complementary blocks independent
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
def Stays (g : X → ℂ) := ∀ t, g (B.move () t).1 = g t.1

omit [T2Space X] in
theorem separate (a : Valid B ν) (cw : Continuous w) (cf : Continuous f) (cg : Continuous g)
    (d : Reads B f) (e : Stays B g) {H : ℂ × ℂ → ℝ} (ch : Continuous H) :
    (∫ x, marginal B ν w x * H (g x,f x) ∂ν) =
      ∫ t, density w t * H (g t.1,f t.2) ∂ν.prod ν := by
  have i : Continuous (fun t : X × X => density w t * H (g t.1,f t.2)) :=
    (density_cont cw).mul (ch.comp ((cg.comp continuous_fst).prodMk (cf.comp continuous_snd)))
  have j : Continuous (fun t : X × X => density w (B.move () t) * H (g t.1,f t.1)) :=
    ((density_cont cw).comp (B.cont ())).mul ((ch.comp (cg.prodMk cf)).comp continuous_fst)
  have r := Momentum.rearranged a (continuous_int i)
  have h (t) : f (B.move () t).2 = f t.1 := by
    rw [← d (B.move () t),B.flip _ _]
  simp only [h,e _] at r
  rw [integral_prod _ (continuous_int j)] at r
  simp only [integral_mul_const] at r
  exact r

omit [T2Space X] in
theorem free_pair (a : Valid B ν) (cw : Continuous w) (cf : Continuous f) (cg : Continuous g)
    (d : Reads B f) (e : Stays B g) (hf : (∫ x, (w x : ℂ) * f x ∂ν) = 0) :
    (∫ x, marginal B ν w x * realPair (g x) (f x) ∂ν) = 0 := by
  rw [separate B a cw cf cg d e (H:=fun t => realPair t.1 t.2)
    (pair_cont continuous_fst continuous_snd)]
  have i : Continuous (fun x => (w x : ℂ) * g x) := (Complex.continuous_ofReal.comp cw).mul cg
  have j : Continuous (fun x => (w x : ℂ) * f x) := (Complex.continuous_ofReal.comp cw).mul cf
  have t (s : X × X) : density w s * realPair (g s.1) (f s.2) =
      realPair ((w s.1 : ℂ) * g s.1) ((w s.2 : ℂ) * f s.2) := by
    rw [density,Update.real_move]
    simp only [realPair,mul_assoc,Complex.re_ofReal_mul]
    ring
  simp_rw [t]
  rw [cross_mean i j,hf]
  simp [realPair]

omit [T2Space X] in
theorem free_norm (a : Valid B ν) (cw : Continuous w) (cf : Continuous f) (cg : Continuous g)
    (d : Reads B f) (e : Stays B g) :
    (∫ x, marginal B ν w x * (‖g x‖^2 * ‖f x‖^2) ∂ν) =
      (∫ x, w x * ‖g x‖^2 ∂ν) * ∫ x, w x * ‖f x‖^2 ∂ν := by
  rw [separate B a cw cf cg d e (H:=fun t => ‖t.1‖^2 * ‖t.2‖^2)
    ((continuous_fst.norm.pow 2).mul (continuous_snd.norm.pow 2))]
  have t (s : X × X) : density w s * (‖g s.1‖^2 * ‖f s.2‖^2) =
      w s.1 * ‖g s.1‖^2 * (w s.2 * ‖f s.2‖^2) := by unfold density; ring
  have c : Continuous (fun s : X × X => w s.1 * ‖g s.1‖^2 * (w s.2 * ‖f s.2‖^2)) :=
    ((cw.mul (cg.norm.pow 2)).comp continuous_fst).mul ((cw.mul (cf.norm.pow 2)).comp continuous_snd)
  simp_rw [t]
  rw [integral_prod _ (continuous_int c)]
  simp only [integral_const_mul,integral_mul_const]

end Sweep

#print axioms Sweep.separate
#print axioms Sweep.free_pair
#print axioms Sweep.free_norm

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
