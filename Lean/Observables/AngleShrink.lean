import AngleLinear

/-!
# Separating the linear price from a uniformly quadratic remainder
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation
open ImplicitRows
variable {d r₀ Z₀ t₀ : ℝ} {Y : Displacement l M}
variable {G W : AnglesAt l M} {ρ : ℝ}

variable {hr : 0 ≤ r}

def shrink (δ ρ : ℝ) (S : EdgeRows l M) (W : AnglesAt l M) : AnglesAt l M :=
  fun j => asSeries M (S j.1 j.2) + ρ⁻¹ • Degrees.dilate (ρ/δ) (fromDegree 2 (W j))

lemma shrink_follows (v : Wide hr δ B P W) (s : Solved τ (fine l M) β C F)
    (ht : 0 < τ) (q : Representative B P S μ c)
    (p : 0 < δ) (m : 0 < ρ) (b : ρ ≤ δ) :
    Follows B P ρ (shrink δ ρ S W) := by
  filter_upwards [Propagation.boxes,v.residual s ht q p m b] with u hu e j
  rw [shrink,eval_eq _ _ hu,map_add,map_smul,← eval_eq,← eval_eq,linear_read _ _ hu,e j,
    Complex.real_smul,← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_add,
    mul_sub,inv_mul_cancel_left₀ m.ne',add_sub_cancel]

lemma shrink_cost (v : Wide hr δ B P W) (h : r ≤ μ)
    (q : Representative B P S μ c) (p : 0 < δ) (m : 0 < ρ) (b : ρ ≤ δ)
    (j : AngleSlot (fine l M)) :
    cost (weight hr j.1.1) (shrink δ ρ S W j) ≤ c + ρ/δ^2 := by
  refine (addCost _ _ _).trans (add_le_add
    ((linear_cost hr h j.1.1 _).trans (q.row j.1 j.2)) ?_)
  rw [scaleCost,abs_of_pos (by positivity : 0 < ρ⁻¹)]
  have e := dilate_cost (div_pos m p).le ((div_le_one p).mpr b) (weight hr j.1.1) (W j) 2
  exact (mul_le_mul_of_nonneg_left
    (e.trans (mul_le_of_le_one_right (sq_nonneg _) (v.1 j))) (inv_pos.mpr m).le).trans_eq
    (by field_simp)

lemma price_at_parent (hr : 0 ≤ r) (u : r ≤ 1)
    (x : Site (fine l M)) (T : OutputSeries M) :
    cost (siteCost r hr (parent l M x)) T ≤ Real.exp 3 * cost (weight hr x) T := by
  let π := fun y : Point M 1 => Slice.corner l M y.get
  have a : Isometry π := Isometry.of_dist_eq fun y z => corner_distance l y.get z.get
  have h := moveCost (rawMark l M) hr (Slice.corner l M (parent l M x)) (scaledSite l x) T
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (pin_bound x) hr).trans
      (mul_le_of_le_one_left (by norm_num) u))) (SpatialCost.nonneg _ _)))
  rw [SpatialCost.cost,SpatialCost.cost]
  apply tsum_congr
  intro n
  have k := a.diam_image ({locate (parent l M x)} ∪ (locate ∘ AnalyticHistory.tail) ''
    (n.support : Set (AngleSlot M)))
  rw [Set.image_union,Set.image_singleton,Set.image_image] at k
  simp only [siteCost,RowSubstitution.w]
  rw [← k]
  rfl

#print axioms shrink_follows
#print axioms shrink_cost
#print axioms price_at_parent

end YMCS.Descent.Chart
