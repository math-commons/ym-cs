import CloverResponseInner
/-! An exact norm identity for all nested conditioning regions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

lemma mixed (a : S ⊆ T) (β : ℝ) (b : Continuous f) :
    pairing β (relax S β f) (relax T β f) =
      pairing β (relax T β f) (relax T β f) := by
  have c : Continuous (fun U => conj (relax T β f U)) := (relax_cont T β b).star
  have q := conjugate_detached (relax_fixed T β f)
  exact (test_against S β b c (nested a q)).symm.trans (test_against T β b c q)

theorem nested_difference (a : S ⊆ T) (p : 0 ≤ β) (b : Continuous f) :
    power β (fun U => relax S β f U - relax T β f U) =
      power β (relax S β f) - power β (relax T β f) := by
  let g := relax S β f
  let j := relax T β f
  have c := relax_cont S β b
  have d := relax_cont T β b
  have x : pairing β g j = pairing β j j := mixed a β b
  have y : pairing β j g = pairing β j j := by
    rw [← pairing_star β g j,x,pairing_star]
  have e : Continuous (fun U => g U-j U) := c.sub d
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← pairing_power p,← pairing_power p,← pairing_power p,
    pairing_left β c d e,pairing_right β c d c,pairing_right β c d d,x,y,sub_self,sub_zero]

end YMCS.Marked.Replicas
end
