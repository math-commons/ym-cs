import HessianDensity
import InteractingDisk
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
variable {v w : Level} {S W : Sub v w} {P₁ : Parameters}
  {T₁ L₁ : ℝ} {k₁ : ℤ} (μ₁ : Measure Colour.Triple) [μ₁.IsAddHaarMeasure]
  (hl : 2 ≤ l.val) (ht : 0 < τ) (p₀ : 0 < t)
  (eq : s₂.r = s₁.r)
  (coup : Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w S W)
variable (ds : Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ q) (hi : q < 1)
  (rate : s₂.r ≤ r)

def hessianCost (l : ℕ+) (r q : ℝ) :=
  logAllowance l r (volumeCost l r) (ratioAt q)

include h lo hi in
theorem price_pos (l : ℕ+) :
    0 ≤ hessianCost l r q := by
  have a : 0 ≤ volumeCost l r := mul_nonneg (by norm_num) (shell_pos _ h).le
  have b : 0 ≤ ratioAt q := by unfold ratioAt; positivity
  have c : 0 < 1-ratioAt q := by unfold ratioAt; linarith
  unfold hessianCost logAllowance diskCost
  positivity

inductive Origin (s₁ s₂ : Scale l m₁ H₁) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q : ℝ) :
    (v w : Level) → Sub v w → AnalyticHistory.Family w.grid → Prop where
  | hessian {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {Y : Dens M} (B : Branch l M β τ A)
      (step : Realized B h s₁.disk.data.pos D K R D₀ δ J₀ ρ t G Y)
      (H : Form (bare l M τ (normalizedAction β A) 1 1))
      (X : Displacement l M) (N V : SeriesMat l M) (η : ℝ)
      (W : AnalyticHistory.Map (fine l M) M) (L : JointLift l M)
      (F : AnalyticHistory.Family M)
      (ce : Certified B H h D R D₀ ρ t m Λ D₁ E q η X N)
      (pos : PositiveChart Λ (ratioAt q) (movingForm H X N) V)
      (feed : Feeds s₁ s₂ B W t R K V L)
      (hess : HessianDensity B s₂.disk.data.pos t Λ (ratioAt q) (hessianCost l r q)
        (movingForm H X N) F) :
      Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q ⟨fine l M,β,C,A,G⟩
        ⟨M,β/l.val,Schur.step l M τ C,B.output,Y⟩ W F

include ht coup ds ang lo rate in
theorem Coupled.stationary :
    ∃ F, Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w W F := by
  cases coup with
  | @of_step M β C A G Y B old step H _ _ η X _ W _ _ V proof =>
    obtain ⟨_,_,_,ce,_,_,_,_,_,pos,feed⟩ := proof
    obtain ⟨T,p,y⟩ := (ds.errors M r h.le).1
    have a : 0 ≤ volumeCost l r := mul_nonneg (by norm_num) (shell_pos _ h).le
    have b : 0 ≤ ratioAt q := by unfold ratioAt; positivity
    have d := hessian_density h.le B h old a b ce.spectrum T p ang y ht ds.tiny
      s₂.disk.data.pos rate pos
    exact ⟨_,.hessian B step H _ _ V η W _ _ ce pos feed d⟩

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
