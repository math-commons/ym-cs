import PhysicalMove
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

variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}


/-- The physical step on a coupled pair of levels uses the very same
classical representatives at both ends, even at large depth. -/
def AvailableOn (s₁ s₂ : Scale l m₁ H₁) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ b y : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
    {G : Dens (fine l M)} {F : Dens M} {n},
    Route l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n (fine l M) β C A G →
    ∀ B : Branch l M β τ A,
    Route l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t (n+1) M (β/l.val)
      (Schur.step l M τ C) B.output F →
    ∀ (H : Form (Slice.bare l M τ (normalizedAction β A) 1 1))
      {η} {Y : Displacement l M} {N V : SeriesMat l M} {L : JointLift l M}
      {S : YMCS.AnalyticHistory.Map (fine l M) M},
    Certified B H h D R D₀ ρ t μ Λ D₁ D₂ θ η Y N →
    PositiveChart Λ (ratioAt θ) (movingForm H Y N) V →
    Feeds s₁ s₂ B S t R K V L →
    ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ ≤ y →
      ∃ (E : Branch l M β τ (candidate n t β A G)), ∃ W₀,
        Move s₁ s₂ R K t b ε δ B E W₀

theorem all_windows (s₁ s₂ : Scale l m₁ H₁)
    (h : 0 < r) (hl : 2 ≤ l.val) (ht : 0 < τ)
    (tune : Tuned R D₀ K ρ δ₀) (gate : Gate t) (D J₀ μ Λ D₁ D₂ θ : ℝ) :
    ∃ b y, 0 < b ∧ b < 1 ∧ 0 < y ∧
      AvailableOn s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ b y := by
  obtain ⟨s,L,v,m,H,W,q,c⟩ := common_core h s₁.disk.data.pos D J₀ hl ht tune gate.pos
  obtain ⟨d,z⟩ := covers c.pos gate
  obtain ⟨f,p,g⟩ := safe_high l c.lower c.upper (div_pos c.rate (by norm_num : (0:ℝ)<4)) W q
  have pd := half_pos z.1
  refine ⟨d/2,min f (d/2 * scaleHigh s₂),pd,(half_lt_self z.1).trans z.2.1,
    lt_min p (mul_pos pd (positive_high s₂)),?_⟩
  intro N β C A G F n prev B after W₁ η Y U V L₁ S cert pos feed ε δ pe pw a
  obtain ⟨E,u⟩ := fixed_center (B := B) c prev after
  obtain ⟨x₀,x₁⟩ := le_min_iff.mp a
  exact ⟨E,make_move pe c.lower c.upper gate z (half_lt_self z.1) pd x₁ (g δ pw x₀)
    u (c.disk prev).germ cert.point cert.spectrum pos feed⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
