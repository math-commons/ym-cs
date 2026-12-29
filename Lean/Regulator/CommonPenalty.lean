import PenaltyRays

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

variable (ht : 0 < τ)

variable {κ E₀ : ℝ}
namespace TrialInput

variable {a : ℝ}

def Supplied (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (K b : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → ∀ B : Branch l M β τ A, ∀ η, 0 ≤ η → η ≤ 1 →
      ∃ U, jointPays (add_nonneg hr hr) K U ∧ Represents B η b U

include s e in
theorem smaller (p : Supplied l τ hr K b) : Supplied l τ hr K (ρ*b) := by
  intro M β C A old B η a d
  obtain ⟨U,f,g⟩ := p old B η a d
  exact ⟨_,scale_cost _ U s e f,rescale_input B U s e g⟩

lemma choose_small (E₀ : ℝ) :
    ∃ κ, 0 < κ ∧ ∀ η, 0 ≤ η → η ≤ 1 → Small E₀ η κ := by
  let k := 2 + 2*|E₀|
  have a : 0 < k := by unfold k; positivity
  refine ⟨k⁻¹,by positivity,?_⟩
  intro η p q
  refine ⟨by positivity,p,?_,?_⟩
  · rw [← div_eq_mul_inv,div_le_one a]
    exact le_add_of_nonneg_right (by positivity)
  rw [show 2*k⁻¹*E₀+η*k⁻¹ = (2*E₀+η)/k by rw [div_eq_mul_inv]; ring,div_le_one a]
  unfold k
  linarith [le_abs_self E₀]

/-- A single normalized mismatch price and a single disk for all solved
histories. All smaller disks have the same price. -/
theorem uniform_mismatch (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ α b₀, 0 < α ∧ 0 < b₀ ∧ ∀ r, ∀ hr : 0 ≤ r, r ≤ α →
    ∃ K, 0 ≤ K ∧ ∀ b, 0 < b → b ≤ b₀ → Supplied l τ hr K b := by
  obtain ⟨_,_,α,_,R,_,w,raw⟩ := actual_rows l ht
  obtain ⟨ρ,p,_,g⟩ := ScoreRows.sizes l
  obtain ⟨a,i,T,t⟩ := recipe p
  obtain ⟨κ,q,m⟩ := choose_small R
  refine ⟨α/4,a*κ,by positivity,by positivity,?_⟩
  intro r h y
  let K := expense τ (a*κ) (mismatchPrice l (r+r) ρ)
  have d : Supplied l τ h K (a*κ) := by
    intro M β C A old B η e₀ e₁
    obtain ⟨_,_,_,z⟩ := raw old B
    have o := add_nonneg h h
    have z₁ (j) : derivativeRow (response B) (r+r) j ≤ R :=
      (monotone B (by linarith : r+r ≤ α/2) j).trans (z j)
    obtain ⟨Q,f,k⟩ := mismatch_rows (M := M) o t p.le g
    have v := m η e₀ e₁
    exact ⟨value B Q η κ (a*κ),cost_value o B Q v z₁ f,
      fun u x hu hx => read_value o B u x Q v z₁ hu hx k⟩
  refine ⟨K,by unfold K expense mismatchPrice; positivity,?_⟩
  intro b h₁ h₂
  have n : Supplied l τ h K (b/(a*κ)*(a*κ)) := smaller h (by positivity : 0 < b/(a*κ)) ((div_le_one (by positivity)).mpr h₂) d
  rwa [div_mul_cancel₀ _ (by positivity : a*κ ≠ 0)] at n

end TrialInput
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
