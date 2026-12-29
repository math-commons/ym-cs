import TrialStep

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

def Runs (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a) (D K R D₀ δ J₀ ρ t : ℝ) :=
  ∀ (n : ℕ) (M : Shape) (β : ℝ), 0 < β →
    ∃ C A G, Route l τ h ha D K R D₀ δ J₀ ρ t n M β C A G

theorem iterate (hb : 0 < b) (k : Fits R D₀ δ σ ρ)
    (iv : Inverses l τ r D) (j : ResponseAt l τ h D K R D₀ δ ρ ((ρ*σ)*b))
    (y : TransitionAt l τ h ha D K R D₀ δ J₀ ρ ((ρ*σ)*b))
    (first : ∀ (M : Shape) (β : ℝ), 0 < β →
      ∃ G, Carries h K ρ ((ρ*σ)*b) β (fun U : Field M => β * Torus.energy U) G)
    (w : Available l τ h D R D₀ δ b) :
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
    obtain ⟨B,g,f⟩ := w old
    obtain ⟨V,t₁,r₁⟩ := Tested.next B h G ha old hb k iv j y c f
    have u := Route.next route B r₁ g t₁
    rw [mul_div_cancel_right₀ _ pos.ne'] at u
    exact ⟨_,_,_,u⟩

theorem sizes (R D₀ : ℝ) (g : 0 < δ) :
    ∃ σ, 0 < σ ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ), Fits R D₀ δ σ ρ := by
  have f (x u : ℝ) (p : 0 < u) : ∀ᶠ y in 𝓝[>] (0:ℝ), x*y < u :=
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (a := (0:ℝ))
      tendsto_id).const_mul x).eventually (gt_mem_nhds (by simpa using p))
  have e : ∀ᶠ σ in 𝓝[>] (0:ℝ), 0 < σ ∧ 64*σ ≤ 1 ∧ D₀*(64*σ*R) ≤ 1/8 := by
    filter_upwards [self_mem_nhdsWithin,f 64 1 one_pos,f (D₀*64*R) (1/8) (by norm_num)]
      with σ p x u
    exact ⟨p,x.le,by linarith⟩
  obtain ⟨σ,p,x,u⟩ := e.exists
  refine ⟨σ,p,?_⟩
  filter_upwards [self_mem_nhdsWithin,f 1 1 one_pos,f R (δ/2) (half_pos g),
    f (2*(3*R)) (1/8) (by norm_num)] with ρ h₁ h₂ h₃ h₄
  exact ⟨p,x,u,h₁,by linarith,h₃.le,by linarith⟩

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
