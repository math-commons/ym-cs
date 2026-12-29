import DepthLocalTest
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
variable {G : Shape}

lemma nearSum.shrink {X Y Z : YMCS.AnalyticHistory.Family M}
    (v : nearSum p δ X Y Z) (w : δ ≤ ε) : nearSum p ε X Y Z :=
  fun t => (v t).trans w

lemma paired_high (v : TrialAnalytic p) (h : Physical p n M F S g)
    (h' : Physical p m M F S' g') (u : 0 < F)
    (d : 0 < D) (c : 0 ≤ η) (cut : η*p.T ≥ 64*(p.C₂/F))
    (a₁ : Live p (3*p.T/4) a) (b : Live p (3*p.T/4) b₁)
    (x₁ : Live p D u₁) (pt : 0 < p.T)
    (tiny : nearSum p δ a b₁ u₁)
    (e : 0 < ε) (pδ : 0 < δ)
    (k : ∀ a b, Live p p.T a → Live p p.T b → MatchAt p δ a b →
      MatchAt p (ε/2) (g a).rows (g' b).rows) :
    ∃ y, Live p (η*D) y ∧ nearSum p ε (g a).rows (g' b₁).rows y := by
  have ax := a₁.weaken (show 3*p.T/4 ≤ p.T by linarith)
  have bx := b.weaken (show 3*p.T/4 ≤ p.T by linarith)
  by_cases q : 16*D < p.T
  · have s : 2 < p.T/(8*D) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have f := k a (b₁+u₁) ax ((b.add x₁).weaken (by linarith)) (near_add tiny le_rfl)
    have w (z : ℂ) (i : z ∈ ball (0:ℂ) (2*(p.T/(8*D)))) :=
      reserve_disk b x₁ d (z := z) (by rw [mem_ball,dist_zero_right] at i; exact i.le)
    obtain ⟨y,r,t⟩ := h'.disk_cost v u bx (by linarith : 1 < p.T/(8*D)) w (half_pos e)
    refine ⟨y,r.weaken (small_price cut c d q),fun z => ?_⟩
    have j := (norm_add_le ..).trans ((add_le_add (f z) (t z)).trans (add_halves ε).le)
    rwa [← add_sub_assoc,sub_add_sub_cancel] at j
  have zero : Live p p.T (0 : YMCS.AnalyticHistory.Family (fine l M)) :=
    (real_empty _ _ _).weaken pt.le
  have z := k 0 0 zero zero (fun i => by rw [sub_self,norm_zero]; exact pδ.le)
  obtain ⟨x,xh,xe⟩ := h.difference u ax zero
  obtain ⟨y,yh,ye⟩ := h'.difference u bx zero
  refine ⟨_,(xh.sub yh).weaken (large_price cut c (le_of_not_gt q)),fun i => ?_⟩
  have a₀ : sumAt x i.val = sumAt (g a).rows i.val - sumAt (g 0).rows i.val :=
    DFunLike.congr_fun xe i
  have b₀ : sumAt y i.val = sumAt (g' b₁).rows i.val - sumAt (g' 0).rows i.val :=
    DFunLike.congr_fun ye i
  rw [sum_minus p,a₀,b₀,sub_sub_sub_comm (sumAt (g a).rows i.val),sub_sub_cancel,sub_sub_cancel]
  exact (z i).trans (half_le_self e.le)

lemma step_plus (h : Physical p n M F S g) (u : 0 < F)
    (i : Live p D u₁) (w : nearSum p (ε/2) (S.run a) (S'.run b₁) (S.run u₁))
    (q : Live p (η*D) y)
    (f : nearSum p (ε/2) (g a).rows (g' b₁).rows y) :
    ∃ z E, Live p E z ∧ YMCS.AnalyticHistory.fits p.s₂.disk.data.pos
      (z - S.run u₁) (η*D) ∧ nearSum p ε (evolve S g a) (evolve S' g' b₁) z := by
  obtain ⟨B,t⟩ := h.propagates u i
  refine ⟨_,_,t.add q,by rw [add_sub_cancel_left]; exact q.1.1,fun v => ?_⟩
  rw [evolve,evolve,sum_plus p,sum_plus p,sum_plus p,add_sub_add_comm,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (w v) (f v)).trans (add_halves _).le)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
