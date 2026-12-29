import MixedAnchors
import MovingBudget
/-!
# The classical, carried and Haar families at a fixed cutoff
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

variable (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {G : Dens (fine l M)} {μ ν : ℝ} {hn : 0 ≤ ν} {hm : 0 ≤ μ}
variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)
variable (pp : 0 < P.rootFee) (pz : 0 < z) (small : z*P.rootFee ≤ 1/4)

open TwoFields.Coarse
namespace Realization
variable (T : YMCS.Vertices.Parameters)

include p a f h pr room pp small hn
theorem mixed_family (hl : 2 ≤ l.val) (k : pays hm K G)
    (le : ν ≤ P.α) (le₀ : ν ≤ μ) (rate : S.r ≤ ν*(1/l.val)) (light : Mixed.light T * K ≤ 1) :
    TwoFields.Anchors S (TwoFields.corners l M) (totalFee 1 s.bound)
      (discounted (j.family V d z ρ G) T) := by
  have w := j.family_bound p a f h pr room S pp small (hn := hn) hl k le le₀ rate
  constructor
  · intro i
    rw [discounted,scaleCost]
    rcases i with i | i
    · change |(1:ℝ)| * cost _ (-(TwoFields.strip 2 _)) ≤ _
      rw [abs_one,one_mul,YMCS.ImageRows.costNeg]
      exact (TwoFields.strip_bound _ _ _).trans
        ((transport_cost (hr := P.ha.le) S.disk.data.pos.le
          (rate.trans (mul_le_mul_of_nonneg_right le (by positivity))) (whereAt l M i) _).trans
          ((site_rate i (j.classic_bound p a f h)).trans (le_max_left _ _)))
    · change |Mixed.light T| * _ ≤ _
      rw [abs_of_pos (Mixed.light_pos T)]
      have n := (Mixed.light_pos T).le
      have u := Mixed.light_le T
      refine (mul_le_mul_of_nonneg_left (w.price (.inr i)) n).trans ?_
      unfold totalFee
      rw [mul_max_of_nonneg _ _ n,mul_max_of_nonneg _ _ n]
      refine max_le ?_ (max_le (light.trans (le_max_of_le_right (le_max_left _ _))) ?_)
      · rcases le_total 0 (3*s.bound) with h' | h'
        · exact (mul_le_of_le_one_left h' u).trans (le_max_left _ _)
        exact (mul_nonpos_of_nonneg_of_nonpos n h').trans
          (le_max_of_le_right (le_max_of_le_left zero_le_one))
      exact (mul_le_of_le_one_left (by norm_num : (0:ℝ) ≤ 2) u).trans
        (le_max_of_le_right (le_max_right _ _))
  · intro i n b
    rw [discounted,YMCS.AbsoluteSeries.scale,w.starts i n b,smul_zero]
end Realization


#print axioms Realization.mixed_family
end
end YMCS.Torus.Vacuum.Slice.Continuation
