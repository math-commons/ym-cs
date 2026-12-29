import TorusStressDrop
/-! A one-sided bound on the second derivative in a fixed neighborhood suffices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}
variable {G : ι → ℝ → ℝ}

def Lower (l : Filter ι) (G : ι → ℝ → ℝ) : Prop :=
  ∃ d K : ℝ, 0 < d ∧ 0 ≤ K ∧
    ∀ᶠ i in l, ∀ s ∈ Set.Ioo (1-d) (1+d), -K ≤ G i s

lemma Lower.control (h : Lower l G) (p : Primitive F G) : NoDrop l F := by
  obtain ⟨d,K,m,n,c⟩ := h
  intro ε e
  let δ := min (1:ℝ) (min d (ε/(K+1)))
  have r : 0 < δ := by unfold δ; positivity
  have a : δ ≤ 1 := min_le_left _ _
  have b : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have g : δ*(K+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < K+1)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,r,?_⟩
  filter_upwards [c] with i v
  constructor
  · intro t w
    obtain ⟨s,j,q⟩ := p.sample i (show 0 < t by linarith [w.1]) w.2
    have f := v s ⟨by linarith [w.1,j.1],by linarith [j.2]⟩
    rw [q,le_div_iff₀ (sub_pos.mpr w.2)] at f
    nlinarith [mul_le_mul_of_nonneg_right (show 1-t ≤ δ by linarith [w.1]) n]
  intro t w
  obtain ⟨s,j,q⟩ := p.sample i one_pos w.1
  have f := v s ⟨by linarith [j.1],by linarith [w.2,j.2]⟩
  rw [q,le_div_iff₀ (sub_pos.mpr w.1)] at f
  nlinarith [mul_le_mul_of_nonneg_right (show t-1 ≤ δ by linarith [w.2]) n]

end YMCS.Marked.Stress
end
