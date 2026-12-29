import TripleSources
import DepthDescription

/-! Strengthening of TripleSources from the YM3-CS checkout at 3e0e664.
The additional conclusions keep the witnesses for comparing depths. -/
set_option autoImplicit false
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}
variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁)) (p : 0 ≤ T₀)

variable {z₀ : ℕ → Level} {S₀ W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {params : ℕ → Parameters} {c₁ d₁ d₂ : ℝ} {w₀ : ℕ}
  (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z₀)
  (links : ∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
    (z₀ i) (z₀ (i+1)) (S₀ i) (W i))
  (cut : ∀ i < n, cuts i ≤ y)
  (sched : Propagation.Assembly.Moving.Sequence.Schedule s₂ (fixedAll s₁ k R K + T₀)
    d₁ n z₀ cuts params)

variable (all : EveryWindow l s₁.r R J₀ δ₀ ρ c₁ d₂ w₀)
    (linear : ∀ i ≤ n, ∀ j, ∀ a : j ≤ i, i-j = w₀ →
      YMCS.AnalyticHistory.Tested s₂.disk.data.pos c₁ d₂ (pieceMap S₀ j i a))
    (hi : θ < 1)
    (kn : T₀ = Propagation.Assembly.Moving.Sequence.target l s₂.r w₀ 0
      (addAll s₁ r θ C₁ k))

def TrialSources (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ c₁ d₂ : ℝ) (w₀ : ℕ) (k : ℤ) (C₁ : ℝ) :=
  let L := addAll s₁ r θ C₁ k
  let T := Propagation.Assembly.Moving.Sequence.target l s₂.r w₀ 0 L
  ∃ a d₀ ε C₂ C₃, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < a ∧ a < d₀ ∧ d₀ < 1 ∧ 0 < ε ∧ ε ≤ a * scaleHigh s₂ ∧
    ∀ {n} {z : ℕ → Level} {S W : ∀ i, Sub (z i) (z (i+1))},
    Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z →
    (∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
      (z i) (z (i+1)) (S i) (W i)) →
    (∀ i ≤ n, ∀ j, ∀ f : j ≤ i, i-j = w₀ →
      YMCS.AnalyticHistory.Tested s₂.disk.data.pos c₁ d₂ (pieceMap S j i f)) →
    temperature (z n) ≤ ε →
    ∀ cuts, Propagation.Assembly.Moving.Sequence.Cut ε n z cuts →
    TrialDescription s₁ s₂ R K t a d₀ τ cuts k L T C₂ C₃ n w₀ z W

/- Uniformity in arbitrary depth, conditional on the classical
prefix, the coupled data and the fixed-window transport test. -/
include ht hl upper ds ang lo eq rate dr budget grid all in
theorem trial_sources (A₀ : Frame.Chart) (tune : Tuned R D₀ K ρ δ₀) (μ D₁ : ℝ) :
    TrialSources s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ c₁ d₂ w₀ k C₁ := by
  unfold TrialSources
  intro L T
  obtain ⟨b,d₀,y,init,geo⟩ := select_triple s₁ s₂ k h hl ht tune (admits_gate ds ang) D J₀
  obtain ⟨a,p,e,desc⟩ := describe_trial geo init
  obtain ⟨u,ε,hu,he,w⟩ := TwoFields.Coarse.prepare s₂ (fixedAll s₁ k R K + T)
  have hc : 0 ≤ TwoFields.Coarse.highPrice l u := by unfold TwoFields.Coarse.highPrice; positivity
  have hc' : 0 ≤ controlled s₂ w₀ u := by
    have a := all 0 (2*TwoFields.Coarse.highPrice l u) le_rfl (by positivity)
    rw [← eq] at a
    exact a.start
  let α := Axial.speed (TwoFields.Coarse.highPrice l u) (controlled s₂ w₀ u)
  have hp : 0 < α := Axial.speed_pos hc hc'
  refine ⟨a,d₀,min (min (min ε (Real.sqrt α)) u) (min y (a*scaleHigh s₂)),_,_,hc,hc',p,e,geo.width.trans_lt geo.upper,
    lt_min (lt_min (lt_min he (Real.sqrt_pos.mpr hp)) hu) (lt_min geo.small (mul_pos p (positive_high s₂))),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro n z S W past cp linear low cuts cut
  have pos := (Schur.history (tower_properties
    (Slice.data (Route.ends _ _ (past.2.1 n le_rfl)).1).2.1).1).1
  obtain ⟨⟨u₁,u₂⟩,u₃⟩ := (show (temperature (z n) ≤ ε ∧
      temperature (z n) ≤ Real.sqrt α) ∧ temperature (z n) ≤ u by
    simpa only [le_min_iff] using (le_min_iff.mp low).1)
  have h₀ := le_min u₁ u₃
  have f : Propagation.Assembly.Moving.Sequence.Cut u n z cuts := fun i hi =>
    ⟨(cut i hi).1,(le_min_iff.mp (le_min_iff.mp (cut i hi).2).1).2⟩
  obtain ⟨params,g⟩ := scheduled h past w pos h₀ f
  have m := fun i hi => le_min_iff.mp (le_min_iff.mp (cut i hi).2).2
  refine desc past (fun i hi => (m i hi).2) ?_
  exact trial_bounds geo ht hl upper ds ang lo eq rate dr budget grid past cp
    (fun i hi => (m i hi).1) g all linear rfl (fun i hi => (f i hi).2) hc'
    (Axial.large pos hc' hc u₂)

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
