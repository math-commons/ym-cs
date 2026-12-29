import LevelWeightedOld
/-!
# A local expansion for the matched action and mismatch
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace YMCS.Level.PureGuard
namespace Dressed
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
open ScoreRows ScoreRows.Propagation Assembly YMCS.SeriesGradient YMCS.ClassicalTail
variable {η y h : ℝ} {R : Dens (fine l M)} {hr : 0 ≤ r}
variable {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V U)}
  {Y : Field (fine l M) → ℂ} {d : ℝ}
open Weighted
variable {C₁ K : ℝ} {i : ℕ}
def costAt (A : Field (fine l M) → ℝ) (V : Field M) (U : Field (fine l M)) :=
  l.val * A U + distance l M U V / 1

def bulk (s : Scale l m H) (C : ℝ) :=
  max (l.val * C) (|(1:ℝ)⁻¹| * (3 * onMismatch s))

structure Heavy (s : Scale l m H) (Z : Form (Slice.bare l M 1 A V U))
    (C : ℝ) (L : Origin l M → HighSeries l M) : Prop where
  price : ∀ i, BoundAt s (whereAt l M i) (L i) (bulk s C)
  reads : ∀ u, ∀ v : ∀ j, |u j| ≤ 1,
    ∑ i, evaluate (unitPoint u v) (L i) =
      ↑(Slice.bare l M 1 A V U (offset Z (scaleHigh s) (wave u)))

theorem heavy_at {Z : Form (Slice.bare l M 1 (normalizedAction β A) V U)}
    (p : Patch s Z U h) (ph : 0 < h) (a : h ≤ y)
    (b : s.r ≤ r) (f : Paid hr C y β A)
    (v : Bound s Z) (w : Small s.η U) (g : ChartSize s.ρ η) (e : Small η V) :
    ∃ L, Heavy s Z C L := by
  obtain ⟨D,d,q⟩ := previous p ph a b f
  obtain ⟨E,j,t⟩ := mismatch v w g e (allowed_pos s).le (min_le_left _ _)
  refine ⟨Sum.elim (fun x => (l.val:ℝ) • D x) (fun x => (1:ℝ)⁻¹ • ∑ i, E x i),?_,?_⟩
  · rintro (x|x)
    · simp only [BoundAt,Sum.elim_inl,whereAt,id,scaleCost,abs_of_nonneg (Nat.cast_nonneg l.val : (0:ℝ) ≤ _)]
      exact (mul_le_mul_of_nonneg_left (d x) (Nat.cast_nonneg _)).trans (le_max_left _ _)
    · simp only [BoundAt,Sum.elim_inr,whereAt,scaleCost]
      refine le_trans ?_ (le_max_right _ _)
      refine mul_le_mul_of_nonneg_left ((sumCost _ _ _).trans ?_) (abs_nonneg _)
      simpa [Axis] using (sum_le_sum (s := univ) (fun i _ => j x i) :
        ∑ i, cost _ (E x i) ≤ ∑ _ : Axis, onMismatch s)
  · intro u hu
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,map_smul,map_sum,q u hu,t u hu,Complex.real_smul,
      ← mul_sum]
    change _ = Complex.ofReal ((l.val:ℝ) * normalizedAction β A (shifted Z U (scaleHigh s) u) +
      distance l M (shifted Z U (scaleHigh s) u) V / (1:ℝ))
    rw [Vacuum.distance,Finset.sum_comm (f := fun i x => defect (lag l M (shifted Z U (scaleHigh s) u) V (x,i))),div_eq_inv_mul]
    simp only [Complex.ofReal_add,Complex.ofReal_mul,scaleHigh,Complex.ofReal_sum,defect]


#print axioms heavy_at

end Dressed

end YMCS.Level.PureGuard
