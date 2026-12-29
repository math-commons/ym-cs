import FixedTrial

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

def Realized (B : Branch l M β τ A) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t : ℝ) (G : Dens (fine l M)) (V : Dens M) :=
  ∃ (H : Form (bare l M τ (normalizedAction β A) 1 1))
    (P : Background l M) (L : Lift l M) (η : ℝ) (X Z : Displacement l M),
    let Q := adjusted P L ρ
    let U := inherited Q.angled G
    Moment (anchor l M) (inverse H) r D ∧ 0 < η ∧
    Reference P L D h R D₀ δ ∧ LocalScore H P ∧ LocalData B Q G t η ∧
    ClosedStep H Q U X Z h (3*R) D₀ K ρ ∧
    AtCenter H B Q G t η X h (3*R) ρ ∧ Compared H Q G X Z h (3*R) D₀ K ρ ∧
    Linked r a ha t ρ R J₀ δ L Q X ∧ V = result Q U X

theorem Tested.next (old : Solved τ (fine l M) β C A)
    (hb : 0 < b) (k : Fits R D₀ δ σ ρ)
    (iv : Inverses l τ r D) (j : ResponseAt l τ h D K R D₀ δ ρ ((ρ*σ)*b))
    (y : TransitionAt l τ h ha D K R D₀ δ J₀ ρ ((ρ*σ)*b))
    (v : Carries h K ρ ((ρ*σ)*b) β A G) (w : Tested B h D R D₀ δ b) :
    ∃ V, Carries h K ρ ((ρ*σ)*b) (β/l.val) B.output V ∧
      Realized B h ha D K R D₀ δ J₀ ρ ((ρ*σ)*b) G V := by
  obtain ⟨H,m⟩ := iv old B
  obtain ⟨P,L,η,u,g,t,f⟩ := Tested.charts B h G H old hb k m v.1 w
  obtain ⟨X,Z,x,c,r⟩ := y old v B H m P L η u g t f
  obtain ⟨b₁,b₂⟩ := j old v B H m P L η u g t f X Z x
  exact ⟨_,c,H,P,L,η,X,Z,m,u,g,t,f,x,b₁,b₂,r,rfl⟩

inductive Route (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t : ℝ) :
    ℕ → (M : Shape) → ℝ → Schur.Cov M → (Field M → ℝ) → Dens M → Prop where
  | first (M : Shape) {β : ℝ} (p : 0 < β) {V : Dens M}
      (v : Carries h K ρ t β (fun U => β * Torus.energy U) V) :
      Route l τ h ha D K R D₀ δ J₀ ρ t 0 M β (Schur.wilson M) (fun U => β * Torus.energy U) V
  | next {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {n : ℕ} {G : Dens (fine l M)} {V : Dens M}
      (past : Route l τ h ha D K R D₀ δ J₀ ρ t n (fine l M) β C A G)
      (B : Branch l M β τ A)
      (step : Realized B h ha D K R D₀ δ J₀ ρ t G V)
      (ok : Solved τ M (β/l.val) (Schur.step l M τ C) B.output)
      (v : Carries h K ρ t (β/l.val) B.output V) :
      Route l τ h ha D K R D₀ δ J₀ ρ t (n+1) M (β/l.val) (Schur.step l M τ C) B.output V

theorem Route.ends {N : Shape} {F : Field N → ℝ} {Q : Schur.Cov N} {V : Dens N} {n : ℕ}
    (z : Route l τ h ha D K R D₀ δ J₀ ρ t n N β Q F V) :
    Solved τ N β Q F ∧ Carries h K ρ t β F V := by
  cases z with
  | first M p v => exact ⟨.start _ p,v⟩
  | next _ _ _ o v => exact ⟨o,v⟩

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
