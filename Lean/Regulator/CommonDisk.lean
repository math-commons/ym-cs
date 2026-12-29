import JointWindow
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

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable {Z : Displacement l M} {G : Dens (fine l M)}
  (H : Form (bare l M τ (normalizedAction β A) 1 1))
  {J : ℝ} {s : ℝ} (hs : 0 < s)

def Roots (l : ℕ+) (τ r D : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → Branch l M β τ A →
    ∃ H : Form (bare l M τ (normalizedAction β A) 1 1),
      Moment (anchor l M) (HighForm.root H.symm) r D ∧
      Moment (anchor l M) (inverse H) r (D*D)

lemma slower_root {E : ℝ} (g : Moment (anchor l M) (HighForm.root W.symm) α E)
    (e : r ≤ α) : Moment (anchor l M) (HighForm.root W.symm) r E := by
  intro i x u a
  have p := (norm_nonneg _).trans (a i)
  simp at p
  exact g i x u fun j => (a j).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e dist_nonneg)) p)

lemma simultaneous_roots (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ α D, 0 < α ∧ ∀ r, 0 < r → r ≤ α → Roots l τ r D ∧ Inverses l τ r (D*D) := by
  obtain ⟨_,_,α,J,_,_,ha,e⟩ := actual_rows l ht
  refine ⟨α,J,ha,?_⟩
  intro r h y
  have b : Roots l τ r J := by
    intro M β C A old B
    obtain ⟨H,_,g,_⟩ := e old B
    have z := slower_root H g y
    exact ⟨H,z,inverse_moment H h z⟩
  refine ⟨b,?_⟩
  intro M β C A old B
  obtain ⟨H,_,f⟩ := b old B
  exact ⟨H,f⟩

/-- One smallness choice before the length, periods, bare coupling and
prices of the incoming or new logarithms. At each tested transition
the displacement used to price the transported logarithm is the same
one used in the physical value of the new classical action. -/
theorem common_disk (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ α D J, 0 < α ∧ 0 ≤ D ∧ 0 ≤ J ∧ ∀ r, ∀ h : 0 < r, r ≤ α →
    (∃ E, Roots l τ r E ∧ D = E*E) ∧ Inverses l τ r D ∧
    ∀ R D₀ δ : ℝ, 1 ≤ R → 0 ≤ D₀ → 0 < δ → δ ≤ 1/4 →
    ∀ s, ∀ hs : 0 < s, s ≤ r →
    ∀ c, 0 ≤ c → ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) →
    ∃ (K : ℝ) (H : ℕ), 0 < K ∧ 0 < H ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), EveryWindow l s R J δ ρ c (d H) H ∧
      ∀ t, 0 < t → t ≤ ρ → Disk t J ∧ TransitionAt l τ h hs D K R D₀ δ J ρ t ∧
      ∀ {n : ℕ} {M : Shape} {β : ℝ} {A : Field M → ℝ},
        Equipped l τ h D R D₀ δ ρ t n M β A → ∃ G, Carries h K ρ t β A G := by
  obtain ⟨α,E,ha,inv⟩ := simultaneous_roots l ht
  obtain ⟨J,q,u⟩ := disks
  refine ⟨α,E*E,J,ha,mul_self_nonneg E,q,?_⟩
  intro r h hr
  obtain ⟨both,f⟩ := inv r h hr
  refine ⟨⟨E,both,rfl⟩,f,?_⟩
  intro R D₀ δ p a w y s hs le c e d j
  obtain ⟨H,n,g⟩ := choose_cost l s p q y e j
  obtain ⟨b,F,z,o⟩ := start_uniform h
  let K := max F (2*(3*R))
  have v := ClassicalTail.tune (by linarith : 0 < 3*R) a (le_max_right F (2*(3*R)))
  have i : 0 < K := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨K,H,i,n,?_⟩
  filter_upwards [v,g,simultaneous_small z w u R] with ρ m b₁ r₁
  obtain ⟨_,r₂,r₃,r₄,r₅,r₆⟩ := r₁
  refine ⟨b₁,?_⟩
  intro t f₁ f₂
  have b₂ := r₆ t f₁ f₂
  refine ⟨b₂,transition h hs hl le y m r₃ r₅ q r₄ b₂ f₂,?_⟩
  intro N M β A equipped
  refine across h hl f f₁ ?_ m r₃ r₅ equipped
  intro M₁ β₁ p₁
  obtain ⟨G,e₁,b₃⟩ := o K (le_max_left _ _) t f₁ (f₂.trans r₂) M₁ β₁ p₁
  exact ⟨G,e₁,fun j => (b₃ j).trans (by gcongr)⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
