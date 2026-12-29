import PulseFactor
/-!
# Cost of a local damping factor in an arbitrary product of face tests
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Vacuum.Forest
variable {β c D t : ℝ} {k : ℤ} {f g : Field N → ℂ}

def sample (β : ℝ) (k : ℤ) (f : Field N → ℂ) := ∫ U, density β k U * f U ∂prior N
def damp (t : ℝ) (i : Place N) (U : Field N) := (Real.exp (-(t*mark true i U)) : ℂ)

lemma damp_factor (v : 0 ≤ t) (i : Place N) : Factor (damp t i) := by
  refine Factor.basic i
    (Complex.continuous_ofReal.comp ((continuous_const.mul (mark_cont true i)).neg.rexp))
    (fun U => ?_) (fun U V a => by simp only [damp,Facet.agree_mark a])
  rw [damp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg v (mark_nn _ _ _))

lemma expense (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Mirror.Funded N β k D c)
    (v : 0 ≤ t) (a : Factor f) (i : Place N) :
    ‖sample β k f - sample β k (fun U => f U * damp t i U)‖ ≤
      (Real.exp c * (t * (2/β))) * ‖Z N β k‖ := by
  have y : 0 < β := by linarith
  rcases v.eq_or_lt with rfl|h
  · simp [damp]
  let r := t * (2/β)
  have z : 0 < r := by unfold r; positivity
  let g (x : ℝ) := 1 - Real.exp (-(t*max x 0))
  have u : Mirror.Charge β (c + (-(c + Real.log r))) g := by
    refine ⟨by unfold g;fun_prop,fun x => sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h.le (le_max_right x 0)))),fun x j => ?_⟩
    rw [show β/2*x - (c + -(c + Real.log r)) = Real.log r + β/2*x by ring,
      Real.exp_add,Real.exp_log z]
    have l := Mirror.factorial_price y 1 j
    simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul] at l
    simp only [r,g,max_eq_left j,mul_assoc]
    linarith only [Real.add_one_le_exp (-(t*x)),mul_le_mul_of_nonneg_left l h.le]
  obtain ⟨F,rfl⟩ := a
  have q := F.charged d p b w u {i}
  rw [card_singleton,Nat.cast_one,mul_one,neg_neg,Real.exp_add,Real.exp_log z,
    expectation,norm_div,div_le_iff₀ ((Real.exp_pos _).trans_le
      (Mirror.signed_tree (β:=β) d p (by linarith) k))] at q
  have a' : Factor F.full := ⟨F,rfl⟩
  have j (B : Field N → ℂ) (s : Factor B) :
      Integrable (fun U => density β k U * B U) (prior N) :=
    ((density_continuous β k).mul s.cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [sample,sample,← integral_sub (j _ a') (j _ (a'.mul (damp_factor v i)))]
  refine le_trans (le_of_eq (congrArg Norm.norm (integral_congr_ae
    (Eventually.of_forall fun U => ?_)))) q
  simp only [prod_singleton,g,max_eq_left (mark_nn _ _ _),Complex.ofReal_sub,
    Complex.ofReal_one,damp]
  ring

#print axioms damp_factor
#print axioms expense

end Pulse
end YMCS.Torus.WilsonLoop.Time
