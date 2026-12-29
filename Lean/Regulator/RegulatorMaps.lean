import RegulatorLevels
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

open Conversion YMCS.Ward MeasureTheory YMCS.Vertices
namespace Sequence
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {A₀ : Frame.Chart} {N : ℕ} {a : ℝ} (ha : 0 < a)
abbrev Sub (v w : Level) := AnalyticHistory.Map v.grid w.grid

variable {v w : Level}
  (live : UniformFeed s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q)

inductive Coupled (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q : ℝ) :
    (v w : Level) → Sub v w → Sub v w → Prop where
  | of_step {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {Y : Dens M} (B : Branch l M β τ A)
      (old : Solved τ (fine l M) β C A)
      (step : Realized B h s₁.disk.data.pos D K R D₀ δ J₀ ρ t G Y)
      (H : Form (bare l M τ (normalizedAction β A) 1 1))
      (P : Background l M) (L : Lift l M) (η : ℝ) (X : Displacement l M)
      (S W : AnalyticHistory.Map (fine l M) M) (T : Fields M) (U₀ : Fields (fine l M))
      (V : SeriesMat l M)
      (proof :
        let Q := adjusted P L ρ
        let U := inherited Q.angled G
        let N := scoreMatrix (forceAt Q G H) X
        Reference P L D h R D₀ δ ∧ LocalData B Q G t η ∧ Y = result Q U X ∧
        Certified B H h D R D₀ ρ t m Λ D₁ E q η (rawSeries B t η X) N ∧
        S.rows = reference L ∧ S.dest = parent l M ∧ W.dest = parent l M ∧
        CloseMaps s₁.disk.data.pos (cellCost s₁.r l) (Conversion.expense ρ R J₀ δ) S W ∧
        W.rows = canonical (Conversion.pass Q.angled X T) U₀ ∧
        PositiveChart Λ (ratioAt q) (movingForm H (rawSeries B t η X) N) V ∧
        Feeds s₁ s₂ B W t R K V (motionMap A₀ B Q.angled X T U₀ V t η (scaleHigh s₂))) :
      Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q ⟨fine l M,β,C,A,G⟩
        ⟨M,β/l.val,Schur.step l M τ C,B.output,Y⟩ S W

include live in
theorem couple {i : ℕ}
    (reached : Level.reached l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t i v)
    (step : Next l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t v w) :
    ∃ S W, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w S W := by
  cases step with
  | integrate B x =>
    obtain ⟨old,c⟩ := Route.ends _ _ reached
    obtain ⟨H,P,L,η,X,p,k,a,b,S,W,y,z,i,j,_,T,U,V,l,v,f⟩ := live old c B x
    exact ⟨S,W,.of_step B old x H P L η X S W T U V ⟨p,k,a,b,y,z,i,j,l,v,f⟩⟩

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
