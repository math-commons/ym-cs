import SelectedDisk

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

open Conversion
variable {a J₀ : ℝ} (ha : 0 < a)

def ExactLift (L₀ : ℝ) (B : Branch l M β τ A) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t : ℝ) (G : Dens (fine l M)) (V : Dens M) :=
  ∃ (H : Form (bare l M τ (normalizedAction β A) 1 1))
    (P : Background l M) (L : Lift l M) (η : ℝ) (X Z : Displacement l M),
    let Q := adjusted P L ρ
    let U := inherited Q.angled G
    Matches L a L₀ ∧ Moment (anchor l M) (inverse H) r D ∧ 0 < η ∧
    Reference P L D h R D₀ δ ∧ LocalScore H P ∧ LocalData B Q G t η ∧
    ClosedStep H Q U X Z h (3*R) D₀ K ρ ∧
    AtCenter H B Q G t η X h (3*R) ρ ∧ Compared H Q G X Z h (3*R) D₀ K ρ ∧
    Linked r a ha t ρ R J₀ δ L Q X ∧ V = result Q U X

theorem select_next {L₀ : ℝ} (old : Solved τ (fine l M) β C A)
    (hb : 0 < b) (k : Fits R D₀ δ σ ρ)
    (iv : Inverses l τ r D) (j : ResponseAt l τ h D K R D₀ δ ρ ((ρ*σ)*b))
    (y : TransitionAt l τ h ha D K R D₀ δ J₀ ρ ((ρ*σ)*b))
    (v : Carries h K ρ ((ρ*σ)*b) β A G) (w : ∃ L, TrialFor L B h D R D₀ δ b ∧ Matches L a L₀) :
    ∃ V, Carries h K ρ ((ρ*σ)*b) (β/l.val) B.output V ∧
      ExactLift L₀ B h ha D K R D₀ δ J₀ ρ ((ρ*σ)*b) G V := by
  obtain ⟨H,m⟩ := iv old B
  obtain ⟨L,t₁,tag⟩ := w
  obtain ⟨P,η,u,g,t,f⟩ := selected_chart B h G L H old hb k m v.1 t₁
  obtain ⟨X,Z,x,c,r⟩ := y old v B H m P L η u g t f
  obtain ⟨b₁,b₂⟩ := j old v B H m P L η u g t f X Z x
  exact ⟨_,c,H,P,L,η,X,Z,tag,m,u,g,t,f,x,b₁,b₂,r,rfl⟩


theorem underlying {V : Dens M} {L₀ : ℝ} (x : ExactLift L₀ B h ha D K R D₀ δ J₀ ρ t G V) :
    Realized B h ha D K R D₀ δ J₀ ρ t G V := by
  obtain ⟨H,P,L,η,X,Z,_,e⟩ := x
  exact ⟨H,P,L,η,X,Z,e⟩

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
