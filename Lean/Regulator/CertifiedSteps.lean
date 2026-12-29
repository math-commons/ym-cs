import MovingDisk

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

def EveryStep (l : ℕ+) (τ : ℝ) (h : 0 < r) (D K R D₀ δ ρ t m Λ D₁ E q : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
    {G : Dens (fine l M)}, Solved τ (fine l M) β C A → Carries h K ρ t β A G →
  ∀ (B : Branch l M β τ A) (H : Form (bare l M τ (normalizedAction β A) 1 1))
    (P : Background l M) (L : Lift l M) (η : ℝ) (X Z : Displacement l M),
    let Q := adjusted P L ρ
    let U := inherited Q.angled G
    Moment (anchor l M) (inverse H) r D → 0 < η →
    Reference P L D h R D₀ δ → LocalScore H P → LocalData B Q G t η →
    ClosedStep H Q U X Z h (3*R) D₀ K ρ →
    AtCenter H B Q G t η X h (3*R) ρ →
    Certified B H h D R D₀ ρ t m Λ D₁ E q η (rawSeries B t η X)
      (scoreMatrix (forceAt Q G H) X)

theorem every (hl : 2 ≤ l.val) (z : Chosen l τ h D K R D₀ ρ m Λ D₁ E q)
    (c : Fits R D₀ δ σ ρ) (u : 0 < t) (lt : t ≤ ρ) :
    EveryStep l τ h D K R D₀ δ ρ t m Λ D₁ E q := by
  intro M β C A G old v B H P L η X Z Q U g a cap f d st j
  obtain ⟨_,_,_,_,b,k,_⟩ := c
  exact actual_disk B h P G L H old b cap f k d a u g v st hl z j lt

open Conversion
variable {a : ℝ} (ha : 0 < a)

def Accompanies (B : Branch l M β τ A) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q : ℝ) (G : Dens (fine l M)) (V : Dens M) :=
  ∃ (H : Form (bare l M τ (normalizedAction β A) 1 1))
    (P : Background l M) (L : Lift l M) (η : ℝ) (X Z : Displacement l M),
    let Q := adjusted P L ρ
    let U := inherited Q.angled G
    Moment (anchor l M) (inverse H) r D ∧ 0 < η ∧
    Reference P L D h R D₀ δ ∧ LocalScore H P ∧ LocalData B Q G t η ∧
    ClosedStep H Q U X Z h (3*R) D₀ K ρ ∧
    AtCenter H B Q G t η X h (3*R) ρ ∧ Compared H Q G X Z h (3*R) D₀ K ρ ∧
    Linked r a ha t ρ R J₀ δ L Q X ∧ V = result Q U X ∧
    Certified B H h D R D₀ ρ t m Λ D₁ E q η (rawSeries B t η X)
      (scoreMatrix (forceAt Q G H) X)

include old in
theorem attach_step {V : Dens M} (b : Carries h K ρ t β A G)
    (e : EveryStep l τ h D K R D₀ δ ρ t m Λ D₁ E q)
    (y : Realized B h ha D K R D₀ δ J₀ ρ t G V) :
    Accompanies B h ha D K R D₀ δ J₀ ρ t m Λ D₁ E q G V := by
  obtain ⟨H,P,L,η,X,Z,w,a,k,f,d,u,j,c,o,v⟩ := y
  exact ⟨H,P,L,η,X,Z,w,a,k,f,d,u,j,c,o,v,e old b B H P L η X Z w a k f d u j⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
