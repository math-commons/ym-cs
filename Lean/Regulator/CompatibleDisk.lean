import StationaryPairs
import GaussianLift
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable {Z : Displacement l M} {G : Dens (fine l M)}
  (H : Form (bare l M τ (normalizedAction β A) 1 1))
  {J : ℝ} {s : ℝ} (hs : 0 < s)

structure Disk (t J : ℝ) : Prop where
  tiny : 0 < t
  angular : ∀ z : Angular.R, Box z → Angular.undo (t • z) =
    YMCS.Ward.Link.rad (length (t • z)) • (t • z)
  lift : ∀ (N : Shape) (u : AngleSlot N → ℝ), Box u →
    Vacuum.lift (atField t (enter t u)) = fun e => put ((t/2) • assemble N u e)
  errors : ∀ (N : Shape) (r : ℝ) (hr : 0 ≤ r),
    (∃ T, Rows (fineMark N) (fineMark N) hr (J*t) T ∧ ConversionAt Angular.test (t/2) T) ∧
    (∃ T, Rows (fineMark N) (fineMark N) hr (J*t) T ∧ ConversionAt Angular.undo t T)

theorem disks : ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), Disk t J := by
  obtain ⟨w,k,g⟩ := conversions
  refine ⟨w,k,?_⟩
  filter_upwards [self_mem_nhdsWithin,box_rad,enter_field,g] with t a b c d
  exact ⟨a,b,c,d⟩

def Linked (r s : ℝ) (hs : 0 < s) (t ρ R J δ : ℝ)
    (L : Lift l M) (Q : Background l M) (X : Displacement l M) :=
  ∃ S V : AnalyticHistory.Map (fine l M) M, S.rows = reference L ∧
    S.dest = parent l M ∧ V.dest = parent l M ∧
    CloseMaps hs (cellCost s l) (expense ρ R J δ) S V ∧
    (∀ D₁ D₂, Pairs D₁ D₂ t Q X → Tracks D₁ D₂ (t/2) V) ∧
    ∃ T U, ConversionAt Angular.test (t/2) T ∧ ConversionAt Angular.undo t U ∧
      V.rows = canonical (pass Q.angled X T) U ∧ GaussianLift r Q.angled X T U V ∧
      Flexible r Q.angled X T U V

theorem link_step (hl : 2 ≤ l.val) (le : s ≤ r) (cap : Reference P L D h R D₀ δ)
    (w : δ ≤ 1/4) (z : Ready (3*R) D₀ K ρ) (a : ρ ≤ 1) (b : R*ρ ≤ δ/2)
    (q : 0 ≤ J) (e : J*ρ ≤ 1/4) (j : Disk t J) (k : t ≤ ρ)
    (m : ClosedStep H (adjusted P L ρ) (inherited (adjusted P L ρ).angled G) X Z
      h (3*R) D₀ K ρ) :
    Linked r s hs t ρ R J δ L (adjusted P L ρ) X := by
  obtain ⟨T,g,f⟩ := (j.errors M r h.le).1
  obtain ⟨U,x,u⟩ := (j.errors (fine l M) r h.le).2
  have i := mul_le_mul_of_nonneg_left k q
  have v := fun y => (g y).trans i
  obtain ⟨S,V,o⟩ := convert h H hs hl le cap w z a b q e v (fun y => (x y).trans i) m
  refine ⟨S,V,o.ref,o.refCell,o.fullCell,o.cost,?_,T,U,f,u,o.full,?_⟩
  all_goals have n := z.positive
  all_goals have p := z.base
  · have y := (raw h cap n a b v (by linarith) m.1.shifted
      (by linarith [z.room]) (by positivity) (by positivity)).2.1
    intro D₁ D₂
    exact track h.le j.tiny j.angular f u v (by linarith) m.1.shifted (by linarith [z.room])
      (by positivity) (by positivity) (fun i => (row_norm _ _ _ _ y i).trans cap.bound.2.1)
      V o.full
  have pack := (pair h.le v (by linarith) m.1.shifted
    (by linarith [z.room]) (by positivity) (by positivity)).2.1
  have lft : accepts h.le δ (adjusted P L ρ).angled := fun i =>
    (addCost _ _ _).trans ((add_le_add (cap.linear i)
      (AnalyticHistory.residual_bound n a _ _ (cap.angles i))).trans (by linarith))
  constructor
  · intro F W
    exact gaussian h.le pack lft w (fun y => (x y).trans i) e V o.full W
  intro m H a₁
  exact flexible h.le pack lft w (fun y => (x y).trans i) e V o.full a₁

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
