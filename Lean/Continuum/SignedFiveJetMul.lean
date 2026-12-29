import SignedFiveJetSum
/-! Leibniz induction with an explicit factor per derivative. -/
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

lemma BJet.mul (a : BJet s D h K f) (b : BJet s D h B g) (u : 0 ≤ K) (v : 0 ≤ B)
    (w : 0 ≤ D) : BJet s D h (2^h*K*B) (fun x => f x * g x) := by
  induction h generalizing K B f g with
  | zero => 
    intro x e
    rw [norm_mul,pow_zero,one_mul]
    exact mul_le_mul (a x e) (b x e) (norm_nonneg _) u
  | succ h ih =>
    have y (x) (e : x ∈ s) : ‖f x*g x‖ ≤ 2^(h+1)*K*B := by
      rw [norm_mul]
      exact mul_le_mul ((a.value x e).trans (le_mul_of_one_le_left u
        (one_le_pow₀ (by norm_num)))) (b.value x e) (norm_nonneg _) (by positivity)
    have x := a.less
    have z := b.less
    obtain ⟨_,p,d,l⟩ := a
    obtain ⟨_,r₀,e,m₀⟩ := b
    refine ⟨y,fun t => p t*g t+f t*r₀ t,fun t o => (d t o).mul (e t o),?_⟩
    have y₁ := ih l z (mul_nonneg u w) v
    have y₂ := ih x m₀ u (mul_nonneg v w)
    rw [show 2^(h+1)*K*B*D = 2^h*(K*D)*B+2^h*K*(B*D) by ring]
    exact y₁.add y₂

end YMCS.Marked.Shell.LocalPhase
end
