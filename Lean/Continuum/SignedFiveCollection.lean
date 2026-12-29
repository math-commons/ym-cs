import SignedFivePriceAll
/-! A normalized law on any finite collection of plaquette windows. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

variable {l c : ℝ}

structure Joint (β : ℝ) (k : ℤ) (x : Fin n → Site N) (v C u : ℝ) : Prop where
  live : 1/2 ≤ ‖fraction β k x v‖
  near : ‖1 - fraction β k x v‖ ≤ u
  raw : ∀ A : Fin n → Field N → ℂ, (∀ j, Box 7 (A j)) →
    ‖expectation β k (scatter x A)‖ ≤ C
  lost : ∀ A : Fin n → Field N → ℂ, (∀ j, Box 7 (A j)) →
    ‖expectation β k (scatter x A) - expectation β k ((allowed x v).indicator (scatter x A))‖ ≤ u
  close : ∀ A : Fin n → Field N → ℂ, (∀ j, Box 7 (A j)) →
    ‖law β k x v (scatter x A) - expectation β k (scatter x A)‖ ≤ u

lemma Products.joint (q : Products β k N n B) (b : 0 < B) (x : Fin n → Site N)
    (p : 0 ≤ β) (d : 0 ≤ v) (a : n * jointPrice n B β v ≤ u)
    (g : u ≤ 1/2) {E : ℝ} (j : 2*(baseBound n B*u+u) ≤ E) :
    Joint β k x v (baseBound n B) E := by
  have z := (q.fraction_bound p x d).trans a
  have f := fraction_large (z.trans g)
  rw [sub_sub_cancel] at f
  have y := base_ge n b.le
  have l : u ≤ E := by
    have t := (norm_nonneg _).trans z
    linarith only [t,j,mul_le_mul_of_nonneg_right y t]
  exact ⟨f,z.trans l,fun _ => q.raw x,fun _ h => ((q.discard x h d).trans a).trans l,
    fun _ h => (q.law_bound x p h d a g).trans j⟩

end YMCS.Marked.Shell.LocalPhase
end
