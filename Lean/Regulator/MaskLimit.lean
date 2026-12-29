import MaskPair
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

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

def HasFixed (p : Setup l τ k) (γ D D' A d : ℝ) (M : Shape)
    (s : ι → ℝ) (depth : ι → ℕ) (L : Filter ι) :=
  ∀ᶠ h in atTop, ∃ e, Tendsto (fixedAt p γ D D' A d M s depth h) L (𝓝 e)

lemma change_scale (hl : 2 ≤ l.val) (u : 0 < b)
    (lo : ∀ᶠ i in L, b ≤ s i)
    (valid : ∀ᶠ F in atTop, ValidAt p γ D D' A V d a σ F) :
    ∀ᶠ h in atTop, ∀ᶠ i in L, ValidAt p γ D D' A V d a σ (s i*l.val^h) := by
  obtain ⟨B,z⟩ := eventually_atTop.mp valid
  filter_upwards [(grow u hl).eventually (eventually_ge_atTop B)] with h x
  exact lo.mono (fun i f => z _ (x.trans (mul_le_mul_of_nonneg_right f (by positivity))))

lemma reindex {δ : ℕ → ℝ} {x y r : ι → ℝ}
    (hr : ∃ t, Tendsto r L (𝓝 t)) (q : Tendsto δ atTop (𝓝 0))
    (h₀ : ∀ᶠ h in atTop, Nonempty (Torus.Pressure.Pair L x y r (δ h))) :
    Torus.Pressure.Calibrated L x y r := by
  obtain ⟨K,h⟩ := eventually_atTop.mp h₀
  have z : Tendsto (fun i : ℕ => i+K) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i K) tendsto_id
  exact ⟨hr,fun i => δ (i+K),q.comp z,fun i => h _ (Nat.le_add_left _ _)⟩

theorem calibration (hl : 2 ≤ l.val)
    (v : 0 < d) (w : 0 < σ) (along : Along p (p.dataAt γ D))
    (valid : ∀ᶠ F in atTop, ValidAt p γ D D' A V d a σ F)
    (q : 0 < B) (u : Tendsto s L (𝓝 B)) (z : Tendsto depth L atTop)
    (x : ∀ᶠ i in L, WindowSize a V (s i) M) (y : ∀ᶠ i in L, WindowSize a V (s i) N)
    (t : HasFixed p γ D D' A d M s depth L) (c : HasFixed p γ D D' A d N s depth L) :
    Torus.Pressure.Calibrated L (fullAt l k M s depth) (fullAt l k N s depth)
      (fun _ => count M / count N) := by
  have lo : ∀ᶠ i in L, B/2 ≤ s i :=
    (u.eventually (lt_mem_nhds (half_lt_self q))).mono (fun i f => f.le)
  refine reindex ⟨_,tendsto_const_nhds⟩ (goes hl M (half_pos q) v w) ?_
  filter_upwards [change_scale hl (half_pos q) lo valid,t,c] with h e f g
  exact assemble q u z v w lo along e x y f g

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
