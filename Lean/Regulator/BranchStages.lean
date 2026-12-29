import CombineTrial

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

namespace Inputs
variable {K₁ : ℝ}

/-- Only histories with this same dilation, starting at a Wilson action. -/
inductive Stage (l : ℕ+) (τ : ℝ) :
    ℕ → (M : Shape) → ℝ → Schur.Cov M → (Field M → ℝ) → Prop where
  | start (M : Shape) {β : ℝ} (p : 0 < β) :
      Stage l τ 0 M β (Schur.wilson M) (fun U => β * Torus.energy U)
  | step {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {n : ℕ} (past : Stage l τ n (fine l M) β C A)
      (B : Branch l M β τ A)
      (ok : Solved τ M (β/l.val) (Schur.step l M τ C) B.output) :
      Stage l τ (n+1) M (β/l.val) (Schur.step l M τ C) B.output

theorem solved {N : Shape} {F : Field N → ℝ} {Q : Schur.Cov N} {n : ℕ}
    (v : Stage l τ n N β Q F) : Solved τ N β Q F := by
  cases v with
  | start N p => exact .start _ p
  | step _ _ ok => exact ok

theorem reached {N : Shape} {F : Field N → ℝ} {Q : Schur.Cov N} {V : Dens N} {n : ℕ}
    (z : Route l τ h ha D K R D₀ δ J₀ ρ t n N β Q F V) : Stage l τ n N β Q F := by
  induction z with
  | first N p v => exact .start _ p
  | next _ B _ o _ past => exact .step past B o

def Steps (l : ℕ+) (τ : ℝ) (h : 0 < r) (D R D₀ δ b : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Stage l τ n (fine l M) β C A →
    ∃ B : Branch l M β τ A, Solved τ M (β/l.val) (Schur.step l M τ C) B.output ∧
      Tested B h D R D₀ δ b

theorem run (hb : 0 < b) (k : Fits R D₀ δ σ ρ)
    (iv : Inverses l τ r D) (j : ResponseAt l τ h D K R D₀ δ ρ ((ρ*σ)*b))
    (y : TransitionAt l τ h ha D K R D₀ δ J₀ ρ ((ρ*σ)*b))
    (first : ∀ (M : Shape) (β : ℝ), 0 < β →
      ∃ G, Carries h K ρ ((ρ*σ)*b) β (fun U : Field M => β * Torus.energy U) G)
    (w : Steps l τ h D R D₀ δ b) :
    Runs l τ h ha D K R D₀ δ J₀ ρ ((ρ*σ)*b) := by
  intro n
  induction n with
  | zero =>
    intro N t ht
    obtain ⟨G,x⟩ := first N t ht
    exact ⟨_,_,_,.first N ht x⟩
  | succ n ih =>
    intro N t ht
    have pos : 0 < (l.val:ℝ) := by exact_mod_cast l.2
    obtain ⟨C,A,G,route⟩ := ih (fine l N) (t*l.val) (by positivity)
    obtain ⟨old,c⟩ := Route.ends h ha route
    obtain ⟨B,g,f⟩ := w (reached h ha route)
    obtain ⟨V,t₁,r₁⟩ := Tested.next B h G ha old hb k iv j y c f
    have u := Route.next route B r₁ g t₁
    rw [mul_div_cancel_right₀ _ pos.ne'] at u
    exact ⟨_,_,_,u⟩

end Inputs
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
