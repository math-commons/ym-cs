import SweepRank
/-!
# Collapse the crossed law to a single cut before paying for exceptional configurations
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
def marginal (ν : Measure X) (w : X → ℝ) (x : X) :=
  ∫ y, density w (B.move () (x,y)) ∂ν

def error (ν : Measure X) (w : X → ℝ) (r : ℝ) (x : X) :=
  max (marginal B ν w x - r * ((∫ y, w y ∂ν) * w x)) 0

def adjusted (ν : Measure X) (w : X → ℝ) (r : ℝ) (f : X → ℂ) :=
  ∫ x, error B ν w r x * ‖f x - avg B ν w f x‖^2 ∂ν

lemma marginal_cont (cw : Continuous w) :
    Continuous (marginal B ν w) :=
  integrate_cont ((density_cont cw).comp (B.cont ()))

lemma error_cont (cw : Continuous w) (r : ℝ) :
    Continuous (error B ν w r) :=
  ((marginal_cont B cw).sub (continuous_const.mul (continuous_const.mul cw))).max continuous_const

variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

theorem collapse (cf : Continuous f) :
    crossed B ν w f =
      ∫ x, marginal B ν w x * ‖f x - avg B ν w f x‖^2 ∂ν := by
  have d : Continuous (fun x => ‖f x - avg B ν w f x‖^2) :=
    (cf.sub (smooth B cw p z cf)).norm.pow 2
  have c : Continuous (fun t : X × X =>
      density w (B.move () t) * ‖f t.1 - avg B ν w f t.1‖^2) :=
    ((density_cont cw).comp (B.cont ())).mul (d.comp continuous_fst)
  rw [crossed,integral_prod _ (continuous_int c)]
  simp only [marginal,integral_mul_const]

theorem refined (a : Valid B ν) (cf : Continuous f) (d : Reads B f) (r : ℝ) :
    spread ν w f ≤ ((1+r) * loss B ν w f + adjusted B ν w r f) / 2 := by
  have e := twice B cw p z a cf d
  rw [collapse B cw p z cf] at e
  let v := fun x => ‖f x - avg B ν w f x‖^2
  have cv : Continuous v := (cf.sub (smooth B cw p z cf)).norm.pow 2
  let W := ∫ x, w x ∂ν
  have i : Integrable (fun x => r * W * (w x * v x)) ν :=
    continuous_int (continuous_const.mul (cw.mul cv))
  have j : Integrable (fun x => error B ν w r x * v x) ν :=
    continuous_int ((error_cont B cw r).mul cv)
  have k : Integrable (fun x => marginal B ν w x * v x) ν :=
    continuous_int ((marginal_cont B cw).mul cv)
  have q : (∫ x, marginal B ν w x * v x ∂ν) ≤ r * loss B ν w f + adjusted B ν w r f := by
    rw [loss,← mul_assoc,← integral_const_mul,adjusted,← integral_add i j]
    apply integral_mono k (i.add j)
    intro x
    have u : 0 ≤ v x := sq_nonneg _
    rw [Pi.add_apply,← mul_assoc,← add_mul,mul_assoc r]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp (le_max_left _ _)) u
  unfold v at q
  linarith only [q,e]

end Sweep

#print axioms Sweep.marginal_cont
#print axioms Sweep.error_cont
#print axioms Sweep.collapse
#print axioms Sweep.refined

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
