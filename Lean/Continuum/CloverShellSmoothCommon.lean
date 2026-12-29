import CloverShellSmoothBoth
import CloverShellLayoutCriterion
/-! Exact fixed-torus reduction comparing only same-stride rectangles on both sides, with no reference alignment assumed of the input. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

lemma ref_null (L : Period) (l : ℕ) :
    armResponse (referenceArm L) (referenceArm L) (referenceArm L) l (diag 0) = 0 := by
  funext q
  let U := referenceArm L
  change (armMean U U U l (diag 0) q - center (beta 1 q.a) l q.ref (diag 0)) / (q.a:ℂ)^3 = 0
  unfold U
  rw [reference_arm,sub_self,zero_div]

theorem pair_iff (l m : ℕ) (b : Axis → ℕ) (a : 0 < m) : FirstEstimate l ↔ PairEstimate l m b := by
  refine ⟨pair_necessary m b,?_⟩
  intro h L w
  obtain ⟨z,v⟩ := h L w
  refine ⟨z,full_of_counts w ?_⟩
  intro S A E t _ _ _
  have u := pair_lift S A E (referenceArm L) (referenceArm L) (referenceArm L)
    l m b a v t (by funext j; fin_cases j <;> rfl)
  rw [pair_eq,ref_null,sub_zero] at u
  exact u

theorem fixed_common (k : ℤ) (m : ℕ) (b : Axis → ℕ) (u : 0 < m) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ PairEstimate k.natAbs m b ∧
      (∀ r : ℕ, 2 ≤ r → ∀ p : Fin r → Label, Settles (reducedWord k.natAbs p)) := by
  rw [reduced_abs k hg hR,pair_iff _ m b u,levels_iff]
end Unpaired

end YMCS.Marked.Shell
end
