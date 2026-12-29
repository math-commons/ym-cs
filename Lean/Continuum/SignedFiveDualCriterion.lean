import SignedFiveStrideRecover
/-! Restrict the inverse couplings and all three integer side counts simultaneously. -/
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

def BothFirst (o : ℕ+) (θ : ℝ) (k : ℤ) :=
  ∀ L ∈ sizes, ∃ z : ℝ,
    Tendsto (fun q => (firstReal k q : ℂ)) (sampledAt (aligned o θ L) id) (𝓝 (z:ℂ))

def BothWords (o : ℕ+) (θ : ℝ) (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, ∃ z : ℂ,
    Tendsto (localRead k p)
      (sampledAt (strideNode (blockPower o.val θ) univ X) Observation.grid) (𝓝 z)

lemma both_first (m₀ : 1 < o.val) (a : 0 ≤ θ) (b₀ : θ < 1) (k : ℕ) :
    FirstEstimate k ↔ BothFirst o θ k := by
  obtain ⟨φ,v,e⟩ := exists_between b₀
  constructor
  · intro h₀ L l
    obtain ⟨z₀,t₀⟩ := (recover_first m₀ a b₀ k).mp h₀ L l
    exact ⟨z₀,t₀.mono_left (sampled_le _ _)⟩
  intro y
  apply (recover_first m₀ (a.trans v.le) e k).mpr
  intro L l
  obtain ⟨z₀,t₀⟩ := y L l
  exact ⟨z₀,diag_stride_recover a v l t₀⟩

lemma both_words (m₀ : 1 < o.val) (a : 0 ≤ θ) (b₀ : θ < 1) (k : ℕ) :
    SeparatedProducts k ↔ BothWords o θ k := by
  obtain ⟨φ,v,e⟩ := exists_between b₀
  constructor
  · intro h₀ n l p X x
    obtain ⟨z₀,t₀⟩ := h₀ n l p X x
    exact ⟨z₀,t₀.mono_left ((sampled_le _ _).trans (stride_le _ _ _))⟩
  intro y
  apply (stride_all k (w:=blockPower o.val φ) (radix_scale m₀ (a.trans v.le) e)).mpr
  intro n l p X x
  obtain ⟨z₀,t₀⟩ := y n l p X x
  exact ⟨z₀,word_stride_recover (o:=o) a v x.1 t₀⟩

theorem dual_criterion (k : ℤ) (m₀ : 1 < o.val) (a : 0 ≤ θ) (b₀ : θ < 1)
    {g R : ℝ} (hg : 0 < g) (hr : 0 < R) :
    FixedTorusLimit g k R ↔ BothFirst o θ k.natAbs ∧ BothWords o θ k.natAbs := by
  rw [reduced_abs k hg hr,both_first m₀ a b₀,both_words m₀ a b₀]

end YMCS.Marked.Shell.LocalPhase
end
