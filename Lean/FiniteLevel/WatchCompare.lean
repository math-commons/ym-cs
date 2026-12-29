import WatchLocal
/-!
# Comparing the marked transform with the continued response under a time history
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

variable {L : Type} (B : Choices (Plane.Links N) L)
variable (f : Fin (n+1) → L)
open Vacuum.Forest
variable (x : Base N) {c D R : ℝ} {w : ℂ}

def transformRaw (β : ℝ) (k : ℕ) (w : ℂ) :=
  ∫ s, density β k s.1 * (event e B f s * Complex.exp (w * Pulse.score e x β s)) ∂lawSample N

lemma averaged_cost (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (y : Mirror.Funded N β k D c) (r : 1 ≤ R) (a : R^2 ≤ β) (h : ‖w‖ ≤ R) :
    ‖answer e B f β k x (wick β w) * Pulse.offset β w - transformRaw e B f x β k w‖ ≤
      (faceCost c R / β) * ‖Z N β k‖ := by
  have z : answer e B f β k x (wick β w) * Pulse.offset β w =
      ∫ s, density β k s.1 * (event e B f s * (Pulse.change e β x (wick β w) s * Pulse.offset β w)) ∂lawSample N := by
    rw [answer,← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only; ring
  have u : Continuous (fun s : Sample N => density β k s.1) :=
    (density_continuous β k).comp continuous_fst
  have q : Continuous (fun s => density β k s.1 * (event e B f s * (Pulse.change e β x (wick β w) s * Pulse.offset β w))) :=
    u.mul ((event_cont e B f).mul ((complex_cont e x _ _).mul continuous_const))
  have v : Continuous (fun s => density β k s.1 * (event e B f s * Complex.exp (w * Pulse.score e x β s))) :=
    u.mul ((event_cont e B f).mul (continuous_const.mul (Complex.continuous_ofReal.comp (score_cont e x β))).cexp)
  rw [z]
  refine average_norm q v fun g => ?_
  have j := local_cost e x (dates e B f) d p b y r a h g
  simp_rw [match_ratio e x (no_self d),match_literal,on_dates] at j
  exact j

#print axioms averaged_cost

end Watch
end YMCS.Torus.WilsonLoop.Time
