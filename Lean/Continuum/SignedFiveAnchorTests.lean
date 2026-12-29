import SignedFiveAnchorFilter
/-! The finite-volume response must cancel only on the indicated test family. -/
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

def ThermalTests (P : Mesh 1 → Prop) (o : ℕ+) (φ : ℝ) (k : ℤ) :=
  (∀ L ∈ sizes, Tendsto (diagShift k) (netFilter P (aligned o φ L) id) (𝓝 0)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, Tendsto (wordShift k p)
    (netFilter P (strideNode (blockPower o.val φ) univ X) Observation.grid) (𝓝 0))

theorem anchor_necessary (P : Mesh 1 → Prop) (o : ℕ+) (θ φ : ℝ)
    (l : FirstEstimate k) (y : SeparatedProducts k) :
    (NetFirst ExactCount o θ k ∧ NetWords ExactCount o θ k) ∧ ThermalTests P o φ k := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro L e
    obtain ⟨z₀,t₀⟩ := l L e
    exact ⟨z₀,t₀.ofReal.mono_left ((net_le _ _ _).trans inf_le_left)⟩
  · intro n h₀ p X e
    obtain ⟨z₀,t₀⟩ := y n h₀ p X e
    exact ⟨z₀,t₀.mono_left ((net_le _ _ _).trans (stride_le _ _ _))⟩
  · intro L e
    obtain ⟨z₀,t₀⟩ := (real_iff k).mpr l L e
    exact (diag_zero t₀).mono_left ((net_le _ _ _).trans inf_le_left)
  intro n h₀ p X e
  obtain ⟨z₀,t₀⟩ := y n h₀ p X e
  exact (words_zero t₀).mono_left ((net_le _ _ _).trans (stride_le _ _ _))

theorem anchor_sufficient (a : 0 ≤ θ) (v : θ < φ) (l : NetFirst ExactCount o θ k)
    (y : NetWords ExactCount o θ k) (u₀ : ThermalTests P o φ k) :
    NetFirst P o φ k ∧ NetWords P o φ k := by
  constructor
  · intro L e
    obtain ⟨z₀,t₀⟩ := l L e
    have w : aligned o φ L ≤ approach (thermalNode (R:=1)) L := inf_le_left
    have g₀ := shift_restore (Q:=id) (tendsto_id.mono_left ((net_le P _ id).trans w))
      ((anchor_aligned o L a v).mono_left (net_le _ _ _)) (t₀.congr (first_real k))
      (u₀.1 L e) (diag_shift k)
    exact ⟨z₀,g₀.congr fun q => (first_real k q).symm⟩
  intro n h₀ p X e
  obtain ⟨z₀,t₀⟩ := y n h₀ p X e
  have g₀ := (grid_tends X).mono_left
    ((net_le P _ Observation.grid).trans (stride_le (blockPower o.val φ) univ X))
  exact ⟨z₀,shift_restore g₀ ((anchor_stride o X a v).mono_left (net_le _ _ _)) t₀
    (u₀.2 n h₀ p X e) (word_shift k p)⟩

end YMCS.Marked.Shell.LocalPhase
end
