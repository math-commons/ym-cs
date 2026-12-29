import MassReturn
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

def Setup.transport (p : Setup l τ k) := rateCost l p.C₂ p.C₃ / (l.val-1)

def discrepancy {N : Shape} (W : Laws N) (x : ℝ) :=
  x + log W.reference - log ‖W.trace‖

/-- The same ledger is used at every prefix. The terminal bound is
two-sided even though the mass transfer only needs one side per box. -/
def Anchor (p : Setup l τ k) (M : Shape) (B : ℝ) (n : ℕ) (C : ℝ) (x : ℕ → ℝ) :=
  (∃ (z : ℕ → Level) (u : Ledger z) (I J : Laws (z n).grid) (T : Profile (z n).grid),
    (z n).grid = M ∧ (z n).coupling = B ∧ x = u.offset ∧
    Nonempty (Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (inputGrid l n M) (B*l.val^n) k n (z n) I J T)) ∧
  |discrepancy (source l k M B n) (x n)| ≤ C ∧
  ∀ i ≤ n, |x i - x n| ≤ p.transport * (count M/B^3) * (B*l.val^(n-i)-B)

theorem FixedAlong.anchor {Q : ℕ → (ℕ → Level) → Prop} (h : FixedAlong p Q M) (hl : 2 ≤ l.val)
    (t : Periods p.C₃ p.r p.t p.s₂.r (1/8) M) :
    ∃ C, ∀ᶠ B : ℝ in atTop, ∀ n, ∃ x, PathLog p Q M B n x ∧ Anchor p M B n C x := by
  obtain ⟨H,D,_,_,s⟩ := h
  obtain ⟨K,r⟩ := bound_energy M p.response (1/8)
  refine ⟨max (log 8 + H) (log 2 + K),?_⟩
  filter_upwards [s,eventually_ge_atTop 1] with B q b n
  obtain ⟨z,W,m,e,a,qz,u,I,J,T,plan,_,bal,_,sharp,_,en,_,ret,_⟩ := q.2 n
  have i : (z 0).grid = inputGrid l n M := by rw [plan.source_grid,m]
  have j : (z 0).coupling = B*l.val^n := by simpa using a 0 (Nat.zero_le _)
  have g := read_loss bal le_rfl p.room.live.le p.room.strict plan.run
  have d := compact_lower (p := p) (F := (z n).coupling)
    (Laws.actual_positive _ _ _) (Laws.initial _ _ _) plan.run.forget.realized.1.run
    ret.1 (by rwa [e]) (by rwa [m]) (plan.last en) (by rwa [m])
  have y := ret.1.2.2.2
  have s₀ : original z k = Laws.start (z 0).grid (z 0).coupling k := rfl
  have z₁ : 0 < (original z k).scale J := Laws.scale_pos (Laws.actual_positive (z 0).grid (z 0).coupling k) J
  have g₁ : log ((original z k).scale J/‖(original z k).trace‖) =
      discrepancy (source l k M B n) (u.offset n) := by
    rw [log_div z₁.ne' ret.1.1.ne',Laws.scale,g,s₀,log_mul (exp_pos _).ne'
      (Laws.reference_pos (Laws.actual_positive _ _ _)).ne',log_exp,
      discrepancy,source,← i,← j]
  refine ⟨u.offset,⟨z,u,I,J,T,m,e,rfl,qz,bal,⟨plan⟩⟩,⟨z,u,I,J,T,m,e,rfl,?_⟩,?_,?_⟩
  · rw [← i,← j]
    exact ⟨plan⟩
  · rw [← g₁]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans d,y.trans (le_max_left _ _)⟩
  intro f hf
  have u₁ := increments plan.row_steps hl sharp hf le_rfl
  have vs : boxSize (z n) = count M / B^3 := by
    change Forest.count (z n).grid / (z n).coupling^3 = _
    rw [m,e]
  rw [vs,e,a f hf] at u₁
  exact u₁

theorem FixedMass.anchor (h : FixedMass p M) (hl : 2 ≤ l.val)
    (t : Periods p.C₃ p.r p.t p.s₂.r (1/8) M) :
    ∃ C, ∀ᶠ B : ℝ in atTop, ∀ n, ∃ x, Anchor p M B n C x := by
  have q : FixedAlong p (fun _ _ => True) M := by
    obtain ⟨H,D,a,b,c⟩ := h
    refine ⟨H,D,a,b,?_⟩
    filter_upwards [c] with B f
    refine ⟨f.1,fun n => ?_⟩
    obtain ⟨z,W,j,k,r,e⟩ := f.2 n
    exact ⟨z,W,j,k,r,trivial,e⟩
  obtain ⟨C,g⟩ := q.anchor hl t
  refine ⟨C,?_⟩
  filter_upwards [g] with B e n
  obtain ⟨x,_,f⟩ := e n
  exact ⟨x,f⟩

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
