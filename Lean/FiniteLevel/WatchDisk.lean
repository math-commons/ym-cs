import WatchCompare
/-!
# Gaussian generating functions decouple from an arbitrary spatial history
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
open YMCS.Marked.FiniteLevel.Flow.Physical

def mass (β : ℝ) (k : ℕ) := expectation β k (history e B f)
def generating (β : ℝ) (k : ℕ) (w : ℂ) := transformRaw e B f x β k w / Z N β k

variable [Fintype L] [Nonempty L]
lemma disk (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (y : Mirror.Funded N β k D c) (r : 1 ≤ R) (a : R^2 ≤ β)
    (q : 4*(k:ℝ)^2*R^2 ≤ β) (h : ‖w‖ ≤ R) :
    ‖generating e B f x β k w - mass e B f β k * Bell.gaussian 4 w‖ ≤ diskCost k c R/β := by
  have j : 0 < β := by linarith
  have z : 0 < ‖Z N β k‖ := (Real.exp_pos _).trans_le
    (Mirror.signed_tree d p (by linarith) _)
  have l := wick_charge r a h k
  have u : 2*k*‖wick β w‖ ≤ 1 := by
    have v := l.trans ((div_le_one j).mpr q)
    nlinarith only [v,sq_nonneg (2*k*‖wick β w‖ - 1)]
  have m : ‖answer e B f β k x (wick β w) * Pulse.offset β w - answer e B f β k x 0 * Pulse.offset β w‖ ≤
      (4*(k:ℝ)^2*R^2/β * ‖Z N β k‖)*amp R := by
    rw [← sub_mul,norm_mul]
    exact mul_le_mul ((response e B f d (by linarith) k x u).trans
      (mul_le_mul_of_nonneg_right l z.le)) (offset_norm r a h) (norm_nonneg _) (by positivity)
  have v : ‖answer e B f β k x 0 * Pulse.offset β w - answer e B f β k x 0 * Bell.gaussian 4 w‖ ≤
      ‖Z N β k‖ * (4*R^4/β * amp R) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (answer_bound e B f d (by linarith) k x) (offset_error r a h)
      (norm_nonneg _) z.le
  have s := averaged_cost e B f x d p b y r a h
  rw [norm_sub_rev] at s
  have q : mass e B f β k = answer e B f β k x 0 / Z N β k := by
    rw [unmarked]
    rfl
  rw [generating,q,div_mul_eq_mul_div,← sub_div,norm_div,div_le_iff₀ z,diskCost]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add s
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add m v)))).trans_eq (by ring)

#print axioms disk


end Watch
end YMCS.Torus.WilsonLoop.Time
