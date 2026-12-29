import LoopStepWindingMode
/-!
# Diffuse winding covectors transpose exactly to the finer grid
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Winding
open YMCS.TreeQuotient YMCS.Torus.Cells YMCS.Torus.Schur
variable {l : ℕ+} {M : Shape}

theorem average (u : Angle (fine l M)) (i : Axis) :
    coeff ((grid l M).full u) 0 i = l.val * coeff u 0 i := by
  let s := (Real.sqrt ((1 / l.val : ℝ) * Fintype.card (Site M)) : ℂ)
  have b : s ≠ 0 := positive_scale (by positivity) _
  have a := mode u 1 i
  rw [Cells.normalized,Cells.normalized,scale_factor] at a
  have e : (l.val : ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  apply mul_left_cancel₀ b
  refine a.trans ?_
  unfold s
  field_simp

def diffuse (m : ℕ) (w : Axis → ℤ) (u : Angle M) : ℂ :=
  ∑ i, ((w i:ℂ)/(m:ℂ)^2) * ∑ x, u x i

lemma sum_full (u : Angle (fine l M)) (i : Axis) :
    (l.val:ℂ)^2 * (∑ x, (grid l M).full u x i) = ∑ x, u x i := by
  have a := average u i
  simp only [coeff,AddChar.zero_apply,one_mul,volume_scale,Nat.cast_mul,Nat.cast_pow] at a
  have e : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  have b := nzVolume M
  field_simp at a
  exact (mul_comm _ _).trans a

theorem pull (m : ℕ) (w : Axis → ℤ) (u : Angle (fine l M)) :
    diffuse m w ((grid l M).full u) = diffuse (l.val*m) w u := by
  apply sum_congr rfl
  intro i _
  have e : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
  rw [← sum_full u i,Nat.cast_mul,mul_pow]
  field_simp

end Winding

end Step

#print axioms Step.Winding.average
#print axioms Step.Winding.sum_full
#print axioms Step.Winding.pull

end YMCS.Torus.WilsonLoop.Time
