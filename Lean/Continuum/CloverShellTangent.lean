import CloverShellAngular
import BareBall
import LinkBallMoment
/-! The global tree-price exponential bound implies a first energy moment with only the logarithm of the price. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}

def avg (w F : Field N → ℝ) := ∫ U, w U / mass N w * F U ∂prior N

lemma int_real {f : Field N → ℝ} (b : Continuous f) : Integrable f (prior N) :=
  b.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma norm_mass (h : 0 < mass N w) : (∫ U, w U / mass N w ∂prior N) = 1 := by
  rw [integral_div,show (∫ U, w U ∂prior N) = mass N w from rfl,div_self h.ne']

lemma tangent (x t : ℝ) : 1 + (x-t) ≤ Real.exp (-t) * Real.exp x := by
  rw [← Real.exp_add,add_comm (-t),← sub_eq_add_neg,add_comm]
  exact Real.add_one_le_exp _

theorem energy_moment (b : Continuous w) (p : ∀ U, 0 ≤ w U) (h : 0 < mass N w)
    (q : SingleMoment w (mass N w) t β B) :
    (t*β) * avg w energy ≤ B := by
  let d := fun U => w U / mass N w
  have y : Continuous d := b.div_const _
  have c := int_real y
  have i : Integrable (fun U => d U * energy U) (prior N) := int_real (y.mul energy_continuous)
  have sum : (∫ U, (1-B) * d U + (t*β) * (d U * energy U) ∂prior N) ≤
      ∫ U, Real.exp (-B) * (d U * Real.exp (energyWeight t β U)) ∂prior N := by
    refine integral_mono ((c.const_mul _).add (i.const_mul _)) (q.1.const_mul _) fun U => ?_
    have v := mul_le_mul_of_nonneg_left (tangent (energyWeight t β U) B)
      (show 0 ≤ d U from div_nonneg (p U) h.le)
    unfold energyWeight at v ⊢
    linarith only [v]
  rw [integral_add (c.const_mul _) (i.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,show (∫ U, d U ∂prior N) = 1 from norm_mass h] at sum
  have m := sum.trans (mul_le_mul_of_nonneg_left q.2 (Real.exp_pos _).le)
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at m
  change (t * β) * (∫ U, d U * energy U ∂prior N) ≤ B
  linarith

end YMCS.Marked.Shell
end
