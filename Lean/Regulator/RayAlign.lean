import RayShift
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

open ShortTrace (Settles Below adjusted traceAt normalized)
variable {H₀ : ℝ → ℝ} {v r : ℕ}

lemma main_coupling (l : ℕ+) (s : ι → ℝ) {i : ι} (u : h ≤ depth i) :
    zoom l s h i*(l.val:ℝ)^(left depth h i) = initial l s depth i := by
  rw [zoom,left,initial,mul_assoc,← pow_add,Nat.add_sub_of_le u]

lemma agrees (l : ℕ+) (s : ι → ℝ) (k : ℤ) (M N : Shape) {i : ι} (u : h ≤ depth i) :
    fullAt l k M (zoom l s h) (left depth h) i -
      count M/count N * fullAt l k N (zoom l s h) (left depth h) i =
    traceAt l depth (adjusted (initial l s depth) k (actualAt l s k depth h N)) h M i := by
  rw [fullAt,fullAt,rawLog,rawLog,main_coupling l s u,traceAt,ShortTrace.adjusted,ShortTrace.normalized,
    actualAt,priceOn,← same_ratio l (depth i-h) M N,div_mul_eq_mul_div,mul_div_assoc]
  rfl

lemma Charges.comparable [L.NeBot] (f : Charges p γ D D' V d H₀)
    (hl : 2 ≤ l.val) (u : Tendsto s L (𝓝 B)) (q : 0 < B) (z : Tendsto depth L atTop)
    (c : FixedCaps p γ D D' V d H₀ s depth L B)
    (x : FitsAt l B V h M) (y : FitsAt l B V h N) :
    Settles L (traceAt l depth (adjusted (initial l s depth) k (actualAt l s k depth h N)) h M) := by
  obtain ⟨_,v,run,w⟩ := f
  obtain ⟨σ,b,g⟩ := w (roomAt l B h) (by unfold roomAt; positivity)
  have t : Settles L (fun i => fullAt l k M (zoom l s h) (left depth h) i -
      count M/count N * fullAt l k N (zoom l s h) (left depth h) i) :=
    normalized_log hl v b run g (by positivity : 0 < B*l.val^h) (u.mul_const _)
      (left_grows z h) (x.window u q) (y.window u q) (c _ _ x) (c _ _ y)
  exact t.change ((z.eventually (eventually_ge_atTop h)).mono (fun i e => agrees l s k M N e))

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
