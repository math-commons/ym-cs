import InteractingMasks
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

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open Conversion
open YMCS.Vertices
variable {κ : ℝ} {m₁ H₁ : ℝ} (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
  (A₁ : Setup l r s₁)
  (eq : s₂.r = s₁.r)
  (rm : Room A₁ D R E Λ q t (scaleHigh s₂))
  (u₁ : scaleHigh s₂ ≤ κ*t)

def Feeds (s₁ s₂ : Scale l m₁ H₁) (B : Branch l M β τ A)
    (S : AnalyticHistory.Map (fine l M) M)
    (t R K : ℝ) (V : SeriesMat l M) (L : JointLift l M) :=
  LiftGerm B t (scaleHigh s₂) V L ∧
  ∀ k₁ : ℤ, ∃ G₁, TestedRows s₁ B S V t (scaleHigh s₂) k₁ R K G₁ L ∧
    ∀ C₁, 0 ≤ C₁ → ∀ incoming : AnalyticHistory.Family (fine l M),
      AnalyticHistory.fits s₂.disk.data.pos incoming C₁ →
        Interaction s₂ B S V t k₁ (fixedCost s₁ k₁ R K+C₁) incoming
          (G₁ + TwoFields.inserted incoming L)

def ChainStep (s₁ s₂ : Scale l m₁ H₁) (B : Branch l M β τ A) (A₀ : Frame.Chart)
    (h : 0 < r) (D K R D₀ δ J₀ ρ t m Λ D₁ E q : ℝ) (G : Dens (fine l M)) (out : Dens M) :=
  ∃ (H : Form (bare l M τ (normalizedAction β A) 1 1))
    (P : Background l M) (L : Lift l M) (η : ℝ) (X : Displacement l M),
    let Q := adjusted P L ρ
    let U := inherited Q.angled G
    let N := scoreMatrix (forceAt Q G H) X
    Reference P L D h R D₀ δ ∧ LocalData B Q G t η ∧ out = result Q U X ∧
    Certified B H h D R D₀ ρ t m Λ D₁ E q η (rawSeries B t η X) N ∧
    ∃ S W : AnalyticHistory.Map (fine l M) M, S.rows = reference L ∧
      S.dest = parent l M ∧ W.dest = parent l M ∧
      CloseMaps s₁.disk.data.pos (cellCost s₁.r l) (Conversion.expense ρ R J₀ δ) S W ∧
      (∀ D₁ D₂, Pairs D₁ D₂ t Q X → Tracks D₁ D₂ (t/2) W) ∧
      ∃ T U₀ V, W.rows = canonical (Conversion.pass Q.angled X T) U₀ ∧
        PositiveChart Λ (ratioAt q) (movingForm H (rawSeries B t η X) N) V ∧
        Feeds s₁ s₂ B W t R K V (motionMap A₀ B Q.angled X T U₀ V t η (scaleHigh s₂))

def UniformFeed (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
    {G : Dens (fine l M)} {out : Dens M}, Solved τ (fine l M) β C A → Carries h K ρ t β A G →
  ∀ (B : Branch l M β τ A), Realized B h s₁.disk.data.pos D K R D₀ δ J₀ ρ t G out →
      ChainStep s₁ s₂ B A₀ h D K R D₀ δ J₀ ρ t m Λ D₁ E q G out

include eq rm u₁ in
theorem uniform_feed (fits : Fits R D₀ δ σ ρ) (lt : t ≤ ρ)
    (em : EveryMotion A₀ l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t m Λ D₁ E q κ) :
    UniformFeed s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q := by
  intro M β C A G out old c B y
  obtain ⟨H,P,L,η,X,Z,_,_,cap,_,lo,_,_,_,v,ce,ci,S,W,o₁,o₂,o₃,o₄,o₅,T,U,_,ou,
    y₁,_,V,_,pv,all⟩ := em old c B y
  obtain ⟨_,_,_,s,e,sm,_⟩ := fits
  have d := all (scaleHigh s₂) (positive_high s₂).le u₁
  have f := d.prepared.lift_germ _ G U ci.shift ou (adjusted_box h P L s e cap sm) lo ce.point
  refine ⟨H,P,L,η,X,cap,lo,v,ce,S,W,o₁,o₂,o₃,o₄,o₅,T,U,V,y₁,pv,f,?_⟩
  intro k
  obtain ⟨G₁,g⟩ := d.rows H e lt k A₁ rm ce.point cap.positive
  exact ⟨G₁,g,fun _ n I a => g.interact eq I n a f rfl⟩
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
