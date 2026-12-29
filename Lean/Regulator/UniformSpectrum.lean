import VacuumBounds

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

variable {p₀ q₀ : ℝ}

variable (T : Op l M) {m γ D₁ : ℝ} {n₀ : ℕ}
open YMCS.SpectralRows

variable {Z V : SeriesMat l M} (v : Value (AngleSlot M →₀ ℕ))

variable {Λ q ε C₀ : ℝ}

def VacuumEstimates (l : ℕ+) (τ : ℝ) (h : 0 < r) (m Λ D₁ E q : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → ∀ (B : Branch l M β τ A)
      (H : Form (bare l M τ (normalizedAction β A) 1 1)),
    (∀ᶠ V in 𝓝 1, Slice.Controlled B m Λ V) ∧
    Moment (anchor l M) H.op r D₁ ∧ (∀ j, derivativeRow (response B) r j ≤ E) ∧
    ∀ n : ℕ, KernelRows.Rows (geo l M h.le) (unitMat (HighForm.Series.step H.op Λ)^n)
      ((3*highShell l r)*q^n)

theorem all_vacua (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ α m Λ D₁ E q, 0 < α ∧ 0 < m ∧ 0 < Λ ∧ 0 ≤ D₁ ∧ 0 ≤ E ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ r, ∀ h : 0 < r, r ≤ α → VacuumEstimates l τ h m Λ D₁ E q := by
  obtain ⟨γ,D,δ,_,E,g,d,f⟩ := actual_rows l ht
  obtain ⟨m,K,p,k,w⟩ := controlled_near l ht
  have a := add_pos k p
  have b : m ≤ K+m := by linarith
  obtain ⟨q,lo,hi⟩ := exists_between (below p a)
  have y := (low a b).trans lo.le
  have c : 0 ≤ max 0 D := le_max_left _ _
  obtain ⟨n,z⟩ := choosePower (by positivity : 0 < 3*(1+(K+m)⁻¹*max 0 D)) (low a b) lo
  refine ⟨min (δ/2) (min γ (γ/(((n:ℝ)+1)*2))),m,K+m,max 0 D,max 0 E,q,
    by positivity,p,a,c,le_max_left _ _,y,hi,?_⟩
  intro r h e M β C A old B H
  obtain ⟨x,j,u⟩ := And.imp_right le_min_iff.mp (le_min_iff.mp e)
  have sl : ((n:ℝ)+1)*(2*r) ≤ γ := by
    convert! (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)*2)).mp u using 1
    ring
  obtain ⟨P,b₀,_,q₀⟩ := f old B
  rw [same_form H P] at b₀
  have k₀ := widen_moment _ b₀ (le_max_right 0 D)
  have e₀ : ∀ᶠ V in 𝓝 1, Slice.Controlled B m (K+m) V := by
    filter_upwards [w old B] with V u
    obtain ⟨W,e⟩ := u
    exact ⟨W,wider W p.le e⟩
  refine ⟨e₀,slow _ k₀ j,fun i => (TrialInput.monotone B x i).trans
    ((q₀ i).trans (le_max_right _ _)),?_⟩
  exact physical_powers h H.op H.symm (vacuum_bounds B H e₀) a b c k₀ sl y z

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
