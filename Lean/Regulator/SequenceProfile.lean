import SequencePrice
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

variable {w : ℕ → ℝ} {f : Period → ℝ}

def Profile (a w : ℕ → ℝ) (g : ℝ) (k : ℤ) (f : Period → ℝ) :=
  ContinuousOn f sizes ∧
    ∀ L ∈ sizes, (boxes a L).NeBot ∧ Tendsto (delivered a w g k) (boxes a L) (𝓝 (f L))

lemma Ready.profile (y : Ready l a g k u n B w) (hl : 2 ≤ l.val)
    (q : 0 < g) (v : Tendsto a atTop (𝓝[>] 0)) (p : ∀ i, 0 < a i) :
    ∃ f : Period → ℝ, Profile a w g k f := by
  have e (L : Period) : ∃ u : ℝ, L ∈ sizes →
      Tendsto (delivered a w g k) (boxes a L) (𝓝 u) := by
    by_cases h : L ∈ sizes
    · obtain ⟨z,r⟩ := y.limit hl q v p h
      exact ⟨z,fun _ => r⟩
    exact ⟨0,fun j => False.elim (h j)⟩
  choose f b using e
  refine ⟨f,?_,fun L h => ⟨boxes_hit v h,b L h⟩⟩
  have c := continuous_returns (allSizes a) (fun x => (delivered a w g k x : ℂ))
    sizes (fun L => (f L : ℂ))
    (fun L h => ⟨boxes_hit v h,Complex.continuous_ofReal.continuousAt.tendsto.comp (b L h)⟩)
  exact Complex.continuous_re.comp_continuousOn c

end
end YMCS.Torus.ObservationGrid
