import DepthRun
import CoreSize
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
variable {v w v' w' : Level} {S : Sub v w} {S' : Sub v' w'}
  {g : LawIndex → Rule v w} {g' : LawIndex → Rule v' w'}
  {z₁ z₂ : ℕ → Level} {book : Ledger z₁} {book' : Ledger z₂}
  {m n' r i : ℕ} {η ε δ B₀ : ℝ}

lemma sumAt_bound {x : YMCS.AnalyticHistory.Family M} (a : Live p D x)
    (u : AngleBox M p.c) : ‖sumAt x u.val‖ ≤ Forest.count M * D := by
  rw [sum_value _ (unit_box (u.property.trans (smaller p).le))]
  exact (FixedSeries.bound p.room.live.le (smaller p).le (coord u.property) _).trans
    (sum_paid _ (fun i => (boundNorm _ _).trans (a.1.1 i)))

lemma center_value {x : YMCS.AnalyticHistory.Family M} (a : Live p D x)
    (u : AngleBox M p.c) :
    oscillation p (∑ j, x j) u = sumAt x u.val := by
  rw [oscillation,← sum_value _ (unit_box (u.property.trans (smaller p).le)),
    ← sum_value _ (unit_box (by simp))]
  simp only [sumAt,a.1.2.1,sum_const_zero,sub_zero]

lemma budget_shrinks (p : Setup l τ k) (M : Shape) (h : 0 < H₀)
    (hp : 0 < p.T) (he : 0 < ε) :
    ∃ i, Forest.count M * YMCS.AnalyticHistory.allowance (price p) H₀ (2*p.T) (i*H₀) ≤ ε := by
  have a : 0 ≤ price p := by unfold price cellCost; positivity
  have f := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 7/8 by norm_num)
    (show (7:ℝ)/8 < 1 by norm_num)
  have g : Tendsto (fun i : ℕ =>
      Forest.count M * ((7/8:ℝ)^i * exposure (price p) H₀ * (2*p.T))) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      ((f.mul_const (exposure (price p) H₀)).mul_const (2*p.T)).const_mul (Forest.count M)
  obtain ⟨i,u⟩ := (g.eventually (ge_mem_nhds he)).exists
  exact ⟨i,(mul_le_mul_of_nonneg_left (allowance_blocks h a (by positivity) i)
    (Forest.count_pos M).le).trans u⟩

lemma Tracing.positive (a : Tracing p γ D P H₀) : 0 < p.T ∧ 0 < H₀ := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,u,_⟩,_⟩ := a.ready 0 (fun _ => 1) p.B le_rfl
  exact ⟨(Record.valid (p := p) u).1,(Record.valid (p := p) u).2.1⟩

lemma Produced.evidence (g : Produced p γ D P H₀ n M F J X) :
    ∃ (z : ℕ → Level) (b : Ledger z) (e : M = (z n).grid),
      F = (z n).coupling ∧ Record p H₀ n b ∧
      ∀ u, oscillation p X.quantum u =
        sumAt (pullFamily e (b.rows n .signed)) u.val := by
  cases g with
  | last _ _ tr _ _ _ _ => exact ⟨_,_,rfl,rfl,tr,center_value (tr.2.2.1 n le_rfl .signed)⟩

set_option maxHeartbeats 600000 in
theorem Tracing.signed (a : Tracing p γ D P H₀) (v : comparedStep p η B₀)
    (hz : 0 ≤ B₀) (no : 0 ≤ η) (slack : exposure (price p) H₀ * η ≤ 1/8) :
    SignedTest p γ D P H₀ := by
  obtain ⟨hp,h⟩ := a.positive
  refine ⟨B₀,?_⟩
  intro B M ε he
  obtain ⟨i,b⟩ := budget_shrinks p M h hp (half_pos he)
  obtain ⟨d,w⟩ := v.chain hz hp no slack (i*H₀) M B _ (half_pos he)
  refine ⟨d+i*H₀,?_⟩
  intro F f _ u n n' hn hn' J J' X X' g g' z
  cases g' with
  | @last z₂ book' _ _ _ tr' _ _ _ _ =>
    obtain ⟨z₁,book,e,q,tr,j⟩ := g.evidence
    obtain ⟨x,hx,r⟩ := w hn' hn tr' tr rfl e q f u
    have y := hx.live n' (Nat.sub_le n' _) le_rfl
    rw [show n'-(n'-i*H₀) = i*H₀ by omega] at y
    rw [center_value (tr'.2.2.1 n' le_rfl .signed),j]
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add (r z) ((sumAt_bound y z).trans b)).trans (add_halves _).le)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
