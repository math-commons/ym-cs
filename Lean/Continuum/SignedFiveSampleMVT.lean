import SignedFiveWordJet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Control on a dense finite sample gives derivative control on a coarser sample. -/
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

open Set
variable {a l w ε x y : ℝ} {u₁ u₂ : ℝ → ℝ} {P : ℂ →L[ℝ] ℝ}

def OftenSmall (a b w ε : ℝ) (f : ℝ → ℝ) :=
  ∀ x, a ≤ x → x+w ≤ b → ∃ y ∈ Icc x (x+w), |f y| ≤ ε

lemma mean_on (t : ∀ z ∈ Icc a b, HasDerivAt u₁ (u₂ z) z)
    (v : a ≤ x) (p : x < y) (l : y ≤ b) :
    ∃ z ∈ Icc a b, u₂ z = (u₁ y-u₁ x)/(y-x) := by
  have d : Icc x y ⊆ Icc a b := Icc_subset_Icc v l
  obtain ⟨z,e,r₀⟩ := exists_hasDerivAt_eq_slope u₁ u₂ p
    (fun j w => (t j (d w)).continuousAt.continuousWithinAt)
    (fun j w => t j (d (Ioo_subset_Icc_self w)))
  exact ⟨z,d (Ioo_subset_Icc_self e),r₀⟩

lemma OftenSmall.advance (e : OftenSmall a b w ε u₁) (p : 0 < w)
    (t : ∀ z ∈ Icc a b, HasDerivAt u₁ (u₂ z) z) :
    OftenSmall a b (3*w) (2*ε/w) u₂ := by
  intro x v l
  obtain ⟨y,⟨i,j⟩,s₀⟩ := e x v (by linarith)
  obtain ⟨z,⟨r₀,g⟩,f₀⟩ := e (x+2*w) (by linarith) (by linarith)
  obtain ⟨s,bs,h₀⟩ := mean_on (a:=x) (b:=x+3*w)
    (fun j b => t j (Icc_subset_Icc v l b)) i (by linarith : y < z) (by linarith)
  refine ⟨s,bs,?_⟩
  rw [h₀,abs_div,abs_of_pos (by linarith : 0 < z-y)]
  have g₀ := (abs_sub (u₁ z) (u₁ y)).trans (by linarith : |u₁ z| + |u₁ y| ≤ 2*ε)
  exact (div_le_div_of_nonneg_right g₀ (by linarith : 0 ≤ z-y)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans g₀) p (by linarith))

end YMCS.Marked.Shell.LocalPhase
end
