import SignedFiveMovingPower
/-! Tests at the actual rectangle and marked coordinates of the input mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

def FirstPower (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (k : ℤ) (R R₁ : Selection) :=
  ∀ L ∈ sizes, MovingPower (anchorFilter P o θ L) id lengths L
    (fun Y d => chosenFirst k R R₁ (rungGrid o θ Y d)) (chosenFirst k R R₁)

def ProductPower (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (k : ℤ) (R : Selection) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    MovingPower (markFilter P o θ X) Observation.grid sample X
      (fun Y d => chosenWord k R p (rungObs o θ Y d)) (chosenWord k R p)

lemma FirstPower.limit (h₀ : FirstPower P o θ k R R₁) : NetChosenFirst P o θ k R R₁ := by
  intro L l
  have t₀ := first_to_mesh P o θ L
  have u₀ : Tendsto lengths (anchorFilter P o θ L) (𝓝 L) :=
    (tendsto_comap_iff.mp t₀).snd_nhds
  exact complex_real_limit.mpr (((h₀ L l).check t₀).limit t₀ u₀)

lemma ProductPower.limit (h₀ : ProductPower P o θ k R) : NetChosenWords P o θ k R := by
  intro n v₁ p X e
  have t₀ := word_to_mesh P o θ X
  have a : Tendsto id (markFilter P o θ X) (approach fieldNode X) :=
    tendsto_id.mono_left ((net_le _ _ _).trans (stride_le _ _ _))
  have u₀ : Tendsto sample (markFilter P o θ X) (𝓝 X) := (tendsto_comap_iff.mp a).snd_nhds
  exact ((h₀ n v₁ p X e).check t₀).limit t₀ u₀

end YMCS.Marked.Shell.LocalPhase
end
