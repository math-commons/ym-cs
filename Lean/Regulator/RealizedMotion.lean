import DisplacedRows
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
variable {a κ : ℝ} (ha : 0 < a) (A₀ : Frame.Chart)

def WithMotion (A₀ : Frame.Chart) (B : Branch l M β τ A) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q κ : ℝ) (G : Dens (fine l M)) (V : Dens M) :=
  ∃ (H : Form (bare l M τ (normalizedAction β A) 1 1))
    (P : Background l M) (L : Lift l M) (η : ℝ) (X Z : Displacement l M),
    let Q := adjusted P L ρ
    let U := inherited Q.angled G
    let N := scoreMatrix (forceAt Q G H) X
    Moment (anchor l M) (inverse H) r D ∧ 0 < η ∧
    Reference P L D h R D₀ δ ∧ LocalScore H P ∧ LocalData B Q G t η ∧
    ClosedStep H Q U X Z h (3*R) D₀ K ρ ∧
    AtCenter H B Q G t η X h (3*R) ρ ∧ Compared H Q G X Z h (3*R) D₀ K ρ ∧
    V = result Q U X ∧
    Certified B H h D R D₀ ρ t m Λ D₁ E q η (rawSeries B t η X) N ∧
    ClassicalSlice B Q U h R K ρ t η X ∧
    ∃ S W : AnalyticHistory.Map (fine l M) M, S.rows = reference L ∧
      S.dest = parent l M ∧ W.dest = parent l M ∧
      CloseMaps ha (cellCost a l) (Conversion.expense ρ R J₀ δ) S W ∧
      (∀ D₁ D₂, Pairs D₁ D₂ t Q X → Tracks D₁ D₂ (t/2) W) ∧
      ∃ T U₀, ConversionAt Angular.test (t/2) T ∧ ConversionAt Angular.undo t U₀ ∧
        W.rows = canonical (Conversion.pass Q.angled X T) U₀ ∧
        Flexible r Q.angled X T U₀ W ∧ Supply A₀ B H Q U X T U₀ W N h D R K E J₀ ρ t η m Λ q κ

def EveryMotion (A₀ : Frame.Chart) (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J₀ ρ t m Λ D₁ E q κ : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
    {G : Dens (fine l M)} {V : Dens M}, Solved τ (fine l M) β C A → Carries h K ρ t β A G →
  ∀ (B : Branch l M β τ A), Realized B h ha D K R D₀ δ J₀ ρ t G V →
      WithMotion A₀ B h ha D K R D₀ δ J₀ ρ t m Λ D₁ E q κ G V

theorem realized_motion (hl : 2 ≤ l.val) (fits : Fits R D₀ δ σ ρ) (lt : t ≤ ρ)
    (ds : Disk t J₀) (ch : Chosen l τ h D K R D₀ ρ m Λ D₁ E q)
    (su : Allows A₀ l r D D₀ R E J₀ Λ q κ ρ)
    (v : EveryStep l τ h D K R D₀ δ ρ t m Λ D₁ E q) :
    EveryMotion A₀ l τ h ha D K R D₀ δ J₀ ρ t m Λ D₁ E q κ := by
  intro M β C A G V old b B y
  obtain ⟨H,P,L,η,X,Z,w,a,k,f,d,u,j,c,o,z,ce⟩ := attach_step B h G old ha b v y
  obtain ⟨S,W,o₁,o₂,o₃,o₄,o₅,T,U,it,ou,y₁,_,fx⟩ := o
  obtain ⟨_,_,_,_,e,sm,_⟩ := fits
  have ci := classical_slice B h P G L H old e X k ch.ready sm hl b Z u d
  refine ⟨H,P,L,η,X,Z,w,a,k,f,d,u,j,c,z,ce,ci,S,W,o₁,o₂,o₃,o₄,o₅,T,U,it,ou,y₁,fx,?_⟩
  exact supplied B h _ _ H A₀ lt a T U it ds X W _ ch ce su fx ci
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
