import SignedFiveCellMotion
import SignedFiveSampleJet
/-! A prescribed finite grid of inverse couplings for each reference count. -/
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

def deltaBeta (q : Mesh 1) := 1 / scaleCount q ^ 4

def IndexedBeta (q : Mesh 1) (b : ℝ) :=
  ∃ z : ℤ, b = leftEnd q + z * deltaBeta q

def SampledGrid (q : Mesh 1) := IndexedBeta q (beta 1 q.a)

lemma delta_positive (q : Mesh 1) : 0 < deltaBeta q := one_div_pos.mpr (pow_pos (count_positive q) _)

lemma grid_hit (q : Mesh 1) (x : ℝ) :
    ∃ y ∈ Set.Icc x (x+deltaBeta q), IndexedBeta q y := by
  let z := ⌈(x-leftEnd q)/deltaBeta q⌉
  refine ⟨_,?_,z,rfl⟩
  have p := delta_positive q
  have a : (x-leftEnd q)/deltaBeta q ≤ z := Int.le_ceil _
  have b : (z:ℝ) < (x-leftEnd q)/deltaBeta q + 1 := Int.ceil_lt_add_one _
  rw [div_le_iff₀ p] at a
  have e := (lt_div_iff₀ p).mp (by linarith only [b] : (z:ℝ)-1 < (x-leftEnd q)/deltaBeta q)
  exact ⟨by linarith,by linarith⟩

lemma re_sampled (e : b ∈ betaCell q) (a : IndexedBeta q b) : SampledGrid (regrid q b e) := by
  rw [SampledGrid,re_beta]
  exact a

lemma mesh_sample (q : Mesh 1) {P : ℂ →L[ℝ] ℝ} (a : ∀ z, |P z| ≤ ‖z‖)
    (y : ∀ b ∈ betaCell q, IndexedBeta q b → ‖f b‖ ≤ ε) :
    OftenSmall (leftEnd q) (rightEnd q) (deltaBeta q) ε (P ∘ f) := by
  intro x h₀ l
  obtain ⟨b,v,w₀⟩ := grid_hit q x
  exact ⟨b,v,(a _).trans (y b (Set.Icc_subset_Icc h₀ l v) w₀)⟩

end YMCS.Marked.Shell.LocalPhase
end
