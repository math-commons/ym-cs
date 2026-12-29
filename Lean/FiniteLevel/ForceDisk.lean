import ForceOffset
/-!
# An inverse-beta error on every fixed complex Laplace disk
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
open YMCS.Marked.FiniteLevel.Flow.Physical

def transform (β : ℝ) (k : ℕ) (w : ℂ) := laplace e x β k w / Z N β k
def diskCost (k : ℕ) (c R : ℝ) :=
  faceCost c R + (4*(k:ℝ)^2 * R^2 + 4*R^4) * amp R

lemma disk (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (y : Mirror.Funded N β k D c) (r : 1 ≤ R) (a : R^2 ≤ β)
    (q : 4*(k:ℝ)^2*R^2 ≤ β) (h : ‖w‖ ≤ R) :
    ‖transform e x β k w - Bell.gaussian 4 w‖ ≤ diskCost k c R/β := by
  have j : 0 < β := by linarith
  have z : 0 < ‖Z N β k‖ := (Real.exp_pos _).trans_le
    (Mirror.signed_tree d p (by linarith) _)
  have l := wick_charge r a h k
  have u : 2*k*‖wick β w‖ ≤ 1 := by
    have v := l.trans ((div_le_one j).mpr q)
    nlinarith only [v,sq_nonneg (2*k*‖wick β w‖ - 1)]
  have m : ‖shifted e β k x (wick β w) * offset β w - Z N β k * offset β w‖ ≤
      (4*(k:ℝ)^2*R^2/β * ‖Z N β k‖)*amp R := by
    rw [← sub_mul,norm_mul]
    exact mul_le_mul ((quadratic e (no_self d) j.le k x u).trans
      (mul_le_mul_of_nonneg_right l z.le)) (offset_norm r a h) (norm_nonneg _) (by positivity)
  have v : ‖Z N β k * offset β w - Z N β k * Bell.gaussian 4 w‖ ≤
      ‖Z N β k‖ * (4*R^4/β * amp R) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (offset_error r a h) z.le
  have s := averaged_cost e x d p b y r a h
  rw [norm_sub_rev] at s
  rw [transform,div_sub' (norm_pos_iff.mp z),norm_div,div_le_iff₀ z,diskCost]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add s
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add m v)))).trans_eq (by ring)

#print axioms disk

end Pulse
end YMCS.Torus.WilsonLoop.Time
