import LoopMarkedPrepare
/-!
# A single scheme, schedule, frame and angular plan working for all admissible contours
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial RegularCover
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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}


open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Stable
open Forest.Fold (roomier)
variable {ξ Z μ₁ H₁ r₀ t₀ : ℝ} {Y : Axis → Series Smoothing.Index}
    (ht : 0 < τ) (w₀ : WallDisk a Y) (z₁ : 0 ≤ Z)
    (space : StageRange l τ Z μ₁ a r₀ t₀) (x₀ : ξ ≤ 1/4)
    (h₁ : Offered l τ Z μ₁ H₁) {S : LadderScheme l τ k} {X : Companion}
    (f : X.ready S.setup.s₁ S.setup.s₂ S.setup.t a ξ r₀ t₀)
    (range : MarkedRange S X)


variable {B₀ H₂ β H₃ : ℝ}
    (room : Slot.Funds S.setup Z μ₁ H₂)
    (rt : rateOut S.setup.s₂ ≤ r₀)
    (env : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) B₀
      (Slot.budget S.setup H₁ H₂))

def WorkingHistory (S : LadderScheme l τ k) (X : Companion) (M : Shape)
    (ξ Z μ₁ H₁ H₂ B₀ H β : ℝ) (n : ℕ) :=
  let p := S.setup
  let Z₀ := Torus.Z (inputGrid l n M) (β*l.val^n) k
  Z₀ = ↑Z₀.re ∧ 0 < Z₀.re ∧
    ∃ (z : ℕ → Level) (u : Ledger z) (I J : Laws (z n).grid)
      (T : Profile (z n).grid) (plan : Schedule (Recorded p.t p.c p.b k u)
        p.s₁ p.s₂ p.R p.K p.t p.c τ (fun _ => p.ε)
        (z 0).grid (z 0).coupling k n (z n) I J T),
      (z 0).grid = inputGrid l n M ∧ (z n).grid = M ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      markedData p S.rate S.bound X n z ∧ u.Balanced p.s₂ p.t p.L p.T n ∧
      CapReturn l p.C₂ p.C₃ H u k n J ∧
      WilsonSteps ξ Z μ₁ H₁ plan ∧
      J.mass/4 ≤ Z₀.re ∧ Z₀.re ≤ 2*J.mass ∧ J.mass/Z₀.re ≤ 4 ∧
      ∃ π₁ : Slot.Plan p.s₁ p.s₂ p.R p.K p.t p.c τ p.ε ξ Z μ₁ H₁ (Slice.rate_pos p.s₂).le
        (z 0).grid (z 0).coupling k n (z n).grid (z n).coupling J.a (Slot.flow plan),
        ∀ C : Contour (z 0).grid, ∀ [NeZero C.word.length],
        ∀ (u : Fin C.word.length → Axis),
          Slot.Multiplicity (Slot.ColourPath.bases C) u B₀ →
          π₁.Outcome C (Slot.budget p H₁ H₂)

lemma late_coupling (p : Setup l τ k) : ∀ᶠ β in atTop, Slot.Ready p.s₂ p.ε β := by
  have r := p.room.scale
  filter_upwards [eventually_ge_atTop (Slot.gain p.s₂ p.ε),
    eventually_ge_atTop (64/p.ε^2)] with β h e
  exact ⟨r,h,by rw [mul_comm]; exact (div_le_iff₀ (sq_pos_of_pos r)).mp e⟩

include ht space room rt f env in
theorem working (hi : 0 < n) (large : Slot.Ready S.setup.s₂ S.setup.ε β)
    (h : SharedHistory S X M ξ Z μ₁ H₁ H₃ β n) :
    WorkingHistory S X M ξ Z μ₁ H₁ H₂ B₀ H₃ β n := by
  obtain ⟨v,p,z,u,I,J,T,plan,e,g,prices,pre,bal,ret,steps,j₁,j₂,j₃⟩ := h
  have hue := all_channels pre.1 ht plan le_rfl steps
  obtain ⟨π₁⟩ := Slot.observed pre.1 (Slice.rate_pos _).le space S.setup.pos f.2.1 rt
    plan le_rfl hue
  have terminal : (z n).coupling = β := by simpa using prices n le_rfl
  refine ⟨v,p,z,u,I,J,T,plan,e,g,prices,pre,bal,ret,steps,j₁,j₂,j₃,π₁,?_⟩
  intro C _ u hm
  exact π₁.wilson room rfl C env hm hi (terminal.symm ▸ large)

#print axioms WorkingHistory
#print axioms late_coupling
#print axioms working
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
