import CloverShellSmoothCycle
/-! Eliminate any prescribed fixed dyadic divisibility condition, uniformly over the three side lengths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

def AtCounts (L : Period) (l m : ℕ) (z : ℂ) :=
  ∀ S A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L),
    rect_size S A E = L → (∀ q, m ∣ S.len q) → (∀ q, m ∣ A.len q) → (∀ q, m ∣ E.len q) →
    Tendsto (armResponse S A E l (diag 0)) (approach thermalNode L) (𝓝 z)

lemma drop_factor {l m : ℕ} {z : ℂ} (h : AtCounts L l (m*2) z) : AtCounts L l m z := by
  intro S A E r s a e
  refine restore_three S A E l m fun i j k =>
    h _ _ _ ?_ (lift_divides S m i s) (lift_divides A m j a) (lift_divides E m k e)
  simp only [rect_size,lift_size]
  exact r

theorem drop_dyadic {l : ℕ} {z : ℂ} (n : ℕ) (h : AtCounts L l (2^n) z) :
    AtCounts L l 1 z := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [pow_succ] at h
    exact ih (drop_factor h)
end Unpaired

end YMCS.Marked.Shell
end
