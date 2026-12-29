import ForceRatio
/-!
# Integrating the four-slot comparison in a complex disk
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}
variable {R : ℝ} {w : ℂ}

lemma complex_cont (β : ℝ) (z : ℂ) : Continuous (change e β x z) := by
  refine continuous_finsetProd _ fun i _ => ?_
  have h := deformed_sep x i (h:=fun b => frame e b 0) (v:=fun b => stream e b 0)
    (A:=fun b => source e b 0) (B:=fun b => source e b (finRotate _ 0))
    ((continuous_apply 0).comp (frame_cont e)) ((continuous_apply 0).comp (stream_cont e))
    ((continuous_apply 0).comp (source_cont e))
    ((continuous_apply (finRotate _ 0)).comp (source_cont e))
  exact (continuous_const.mul ((h.cont z).sub (h.cont 0))).cexp

def laplace (β : ℝ) (k : ℕ) (w : ℂ) :=
  ∫ s, density β k s.1 * Complex.exp (w * score e x β s) ∂lawSample N

lemma score_cont (β : ℝ) : Continuous (score e x β) :=
  continuous_const.mul (force_cont e x)

lemma averaged_cost (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (y : Mirror.Funded N β k D c) (r : 1 ≤ R) (a : R^2 ≤ β) (h : ‖w‖ ≤ R) :
    ‖shifted e β k x (wick β w) * offset β w - laplace e x β k w‖ ≤
      (faceCost c R / β) * ‖Z N β k‖ := by
  have z : shifted e β k x (wick β w) * offset β w =
      ∫ s, density β k s.1 * (change e β x (wick β w) s * offset β w) ∂lawSample N := by
    rw [shifted,← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only; ring
  have u : Continuous (fun s : Sample N => density β k s.1) :=
    (density_continuous β k).comp continuous_fst
  have q : Continuous (fun s => density β k s.1 * (change e β x (wick β w) s * offset β w)) :=
    u.mul ((complex_cont e x _ _).mul continuous_const)
  have v : Continuous (fun s => density β k s.1 * Complex.exp (w * score e x β s)) :=
    u.mul (continuous_const.mul (Complex.continuous_ofReal.comp (score_cont e x β))).cexp
  rw [z]
  refine average_norm q v fun g => ?_
  have j := local_cost e x d p b y r a h g
  simp_rw [match_ratio e x (no_self d),match_literal] at j
  exact j

#print axioms complex_cont
#print axioms score_cont
#print axioms averaged_cost

end Pulse
end YMCS.Torus.WilsonLoop.Time
