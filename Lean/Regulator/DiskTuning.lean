import UniformSpectrum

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

def sizeAt (l : ℕ+) (r D R E t : ℝ) := t*(E+upper l r D R / 8)
def ratioAt (q : ℝ) := (q+1)/2
def volumeCost (l : ℕ+) (r : ℝ) := 3*highShell l r

structure Chosen (l : ℕ+) (τ : ℝ) (h : 0 < r) (D K R D₀ ρ m Λ D₁ E q : ℝ) : Prop where
  vacua : VacuumEstimates l τ h m Λ D₁ E q
  ready : Ready (3*R) D₀ (max K (2*(3*R))) ρ
  lower : 0 < m
  top : 0 < Λ
  price : 0 ≤ D₁
  derivative : 0 ≤ E
  lo : 0 ≤ q
  hi : q < 1
  room : q + volumeCost l r * allowance Λ D₁ (sizeAt l r D R E ρ) (2*(3*R*ρ)) ≤ ratioAt q

theorem choose (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ α m Λ D₁ E q, 0 < α ∧ ∀ r, ∀ h : 0 < r, r ≤ α →
      ∀ D K R D₀, 1 ≤ R → 0 ≤ D₀ →
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), Chosen l τ h D K R D₀ ρ m Λ D₁ E q := by
  obtain ⟨α,m,Λ,D₁,E,q,b,p,k,c,e,x,y,u⟩ := all_vacua l ht
  refine ⟨α,m,Λ,D₁,E,q,b,?_⟩
  intro r h g D K R D₀ z j
  let f := fun ρ : ℝ => q + volumeCost l r * allowance Λ D₁ (sizeAt l r D R E ρ) (2*(3*R*ρ))
  have a : Continuous f := by unfold f allowance perturb width sizeAt; fun_prop
  have i : f 0 < ratioAt q := by
    simp [f,allowance,perturb,width,sizeAt,ratioAt]
    linarith
  have d := ClassicalTail.tune (by linarith : 0 < 3*R) j (le_max_right K (2*(3*R)))
  filter_upwards [d,mem_nhdsWithin_of_mem_nhds ((a.tendsto 0).eventually (ge_mem_nhds i))] with ρ s n
  exact ⟨u r h g,s,p,k,c,e,x,y,n⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
