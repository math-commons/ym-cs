import ShellRemainder
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold
variable {w : ℕ → ℝ} {x : Site M} {f : Field M → ℂ}

open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Degrees
open Real Metric YMCS.Ward.Path
variable {J : Type} {p : J → Site M × Axis} {u : J → ℝ} {L C G μ : ℝ}
variable {P : Series J} {m : J →₀ ℕ}

open YMCS.SeriesGradient

def weights (G μ : ℝ) (i : ℕ) := exp (-(μ*i))*G

lemma weights_nn (a : 0 ≤ G) (μ : ℝ) (i : ℕ) : 0 ≤ weights G μ i :=
  mul_nonneg (exp_pos _).le a

/-- An invariant germ on the fixed real chart, already centered.
The spatial norm is the one used by the substitutions. -/
structure Taylor (f : Field M → ℂ) (x : Site M) (r C L μ : ℝ) where
  J : Type
  p : J → Site M × Axis
  P : Series J
  u : Field M → J → ℝ
  decay : 0 ≤ μ
  nn : 0 ≤ L
  equality : ∀ V, Small (3*r) V → f V = evaluateReal P (u V)
  size : ∀ V, Small (3*r) V → ∀ i, |u V i| ≤ 1
  angle : ∀ V, Small (3*r) V → ∀ i, |u V i| ≤ L*op.d (V (p i)) 1
  order : ∀ m, entry m P ≠ 0 → 2 ≤ deg m
  row : YMCS.SpatialCost.cost (weight p x decay) P ≤ C
  invariant : ∀ g V, Small r V → Small (3*r) (rotate g V) → f V = f (rotate g V)

def Taylor.layers (t : Taylor f x r C L μ) (R : ℕ) (a : C ≤ G*r^2) (b : C*L^2 ≤ G) :
    Layers f x r R (weights G μ) where
  part j V := selected t.P (t.u V) t.p x (fun m => m = j)
  invariant := t.invariant
  tail K _ V v := by
    rw [t.equality V v,peel _ (t.size V v),weights,mul_assoc]
    exact (shell_tail t.decay (t.size V v) t.row).trans
      (mul_le_mul_of_nonneg_left a (exp_pos _).le)
  local_sq j _ V v d h k := by
    have m (i : t.J) (z : inner x (j+1) (t.p i).1) : |t.u V i| ≤ L*d :=
      (t.angle V v i).trans (mul_le_mul_of_nonneg_left (k _ z (t.p i).2) t.nn)
    refine (shell_inner t.decay (t.size V v) t.order t.row (mul_nonneg t.nn h) m).trans ?_
    rw [weights,mul_pow,← mul_assoc,mul_assoc _ C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (exp_pos _).le)
      (sq_nonneg _)
end Fold

end
end YMCS.Torus.Vacuum.Forest
