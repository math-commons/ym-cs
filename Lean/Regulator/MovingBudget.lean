import CarriedDensity
import CenteredClassic
import DirectHaar
import UnscaledPositions
import ImageRows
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

def allRows (F : Entries l M → Series (Letter l M))
    (U : Site (fine l M) → Series (Letter l M)) (V : SeriesMat l M) (z : ℝ) :
    TwoFields.Source l M (AngleSlot M) :=
  Sum.elim (cubicRows F)
    (Sum.elim (fun i => TwoFields.strip 0 (U i)) (fun i => TwoFields.strip 0 (haarLog V z i)))

lemma orders (U : Site (fine l M) → Series (Letter l M))
    (i : RootIndex l M) (n : TwoFields.Key l M (AngleSlot M))
    (b : deg (TwoFields.high n) ≤ surplus i) : entry n (allRows F U V z i) = 0 := by
  rcases i with i|i|i
  · change entry n (-(TwoFields.strip 2 _)) = 0
    change deg (TwoFields.high n) ≤ 2 at b
    change projection n (-_) = _
    rw [map_neg,neg_eq_zero]
    change entry n (TwoFields.strip 2 _) = _
    rw [TwoFields.strip_coeff,if_neg (not_lt.mpr b)]
  all_goals
    change entry n (TwoFields.strip 0 _) = 0
    change deg (TwoFields.high n) ≤ 0 at b
    rw [TwoFields.strip_coeff,if_neg (not_lt.mpr b)]

def totalFee (K D : ℝ) := max (3*D) (max K 2)

namespace Realization
def family (V : SeriesMat l M) (d z ρ : ℝ) (G : Dens (fine l M)) :=
  allRows (j.classic V d z) (j.carried V d z ρ G) V z

include p a f h pr room pp small hn
theorem family_bound (hl : 2 ≤ l.val) (k : pays hm K G)
    (le : ν ≤ P.α) (le₀ : ν ≤ μ) (rate : S.r ≤ ν*(1/l.val)) :
    TwoFields.Anchors S (TwoFields.corners l M) (totalFee K s.bound) (j.family V d z ρ G) := by
  have pos := f.2.2.1
  refine ⟨?_,orders _⟩
  rintro (i|i|i)
  · change cost _ (-(TwoFields.strip 2 _)) ≤ _
    rw [YMCS.ImageRows.costNeg]
    exact (TwoFields.strip_bound _ _ _).trans
      ((transport_cost (hr := P.ha.le) S.disk.data.pos.le
        (rate.trans (mul_le_mul_of_nonneg_right le (by positivity))) (whereAt l M i) _).trans
        ((site_rate i (j.classic_bound p a f h)).trans (le_max_left _ _)))
  · exact (TwoFields.strip_bound _ _ _).trans
      ((transport_cost (hr := hn) S.disk.data.pos.le rate i _).trans
        ((j.carried_bound p a f h pr room hl k le le₀ i).trans
          ((le_max_left _ _).trans (le_max_right _ _))))
  · have w := pow_le_pow_left₀ (mul_pos pos pp).le small 2
    have e : 8*(3*(z*P.rootFee)^2) ≤ 2 := by linarith
    exact (TwoFields.strip_bound _ _ _).trans
      ((transport_cost (hr := P.ha.le) S.disk.data.pos.le
        (rate.trans (mul_le_mul_of_nonneg_right le (by positivity))) i.val.1 _).trans
        ((haar_jac h pp pos small i).1.trans
          (e.trans ((le_max_right _ _).trans (le_max_right _ _)))))
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
