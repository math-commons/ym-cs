import OrbitHistory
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
variable {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ : ℝ}

variable (av : AvailableOn s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ b y)
    (ht : 0 < τ)


def Completed (s₁ s₂ : Scale l m₁ H₁) (R K t b τ : ℝ) (cuts : ℕ → ℝ)
    (N : Shape) (β₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level) :=
  ∃ I J T, OrbitRun s₁ s₂ R K t b τ cuts N β₀ k n v I J T

include av ht in
theorem coupled_step
    (first : v.reached l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n)
    (last : w.reached l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t (n+1))
    (cp : Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ v w U U')
    (lo : 0 < cuts n) (hi : cuts n ≤ y)
    (past : Completed s₁ s₂ R K t b τ cuts N β₀ k n v) :
    Completed s₁ s₂ R K t b τ cuts N β₀ k (n+1) w := by
  cases cp with
  | @of_step M β C A G F B old z H P L η X S W T U V proof =>
    have hb := (Schur.history (tower_properties (data old).2.1).1).1
    let ε := Real.sqrt (l.val/β)
    have p : 0 < ε := by unfold ε; positivity
    have r₀ : β * ε^2 = l.val := by
      unfold ε
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    obtain ⟨_,_,_,cert,_,_,_,_,_,pos,feed⟩ := proof
    obtain ⟨I,J,T₀,m⟩ := past
    obtain ⟨E,W₀,o⟩ := av first B last H cert pos feed p lo hi
    exact ⟨_,_,_,.next m p lo r₀ (by unfold heat; positivity) o⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
