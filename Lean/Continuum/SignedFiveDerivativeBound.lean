import SignedFiveBetaDensity
/-! Simultaneous value and derivative bounds on one interval. -/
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

def BJet (s : Set ℝ) (D : ℝ) : ℕ → ℝ → (ℝ → ℂ) → Prop
  | 0, K, f => ∀ x ∈ s, ‖f x‖ ≤ K
  | h+1, K, f => (∀ x ∈ s, ‖f x‖ ≤ K) ∧
    ∃ g : ℝ → ℂ, (∀ x ∈ s, HasDerivAt f (g x) x) ∧ BJet s D h (K*D) g

lemma BJet.value (a : BJet s D h K f) : ∀ x ∈ s, ‖f x‖ ≤ K := by
  cases h
  · exact a
  exact a.1

lemma BJet.more (a : BJet s D h K f) (b : 0 ≤ D) (v : K ≤ B) : BJet s D h B f := by
  induction h generalizing K B f with
  | zero => exact fun x e => (a x e).trans v
  | succ h ih =>
    obtain ⟨p,g,d,u⟩ := a
    exact ⟨fun x e => (p x e).trans v,g,d,ih u (mul_le_mul_of_nonneg_right v b)⟩

lemma BJet.less (a : BJet s D (h+1) K f) : BJet s D h K f := by
  induction h generalizing K f with
  | zero => exact a.1
  | succ h ih =>
    obtain ⟨p,g,d,u⟩ := a
    exact ⟨p,g,d,ih u⟩

lemma BJet.constant (s : Set ℝ) (a : 0 ≤ D) (h : ℕ) (z : ℂ) :
    BJet s D h ‖z‖ (fun _ => z) := by
  induction h generalizing z with
  | zero => exact fun _ _ => le_rfl
  | succ h ih =>
    exact ⟨fun _ _ => le_rfl,fun _ => 0,fun _ _ => hasDerivAt_const _ _,
      (ih 0).more a (by rw [norm_zero]; positivity)⟩

end YMCS.Marked.Shell.LocalPhase
end
