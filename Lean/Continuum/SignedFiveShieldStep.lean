import SignedFiveShieldFold
import SignedFiveLockGap
/-! Closure under one accepted kernel, with one extra power of precision at input. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

theorem Shield.step (b : Shield q (distanceIn o r) (portion o*t) w (j+1) T z₀)
    (l : Integrable T (prior _)) (a : q.a ≤ 1) (u : 1 ≤ r) (c₀ : 0 ≤ t)
    (p : t ≤ MarkFlow.radius B) (v : 0 ≤ s)
    (e : walkFee q r w * noiseCost M s (portion o*t) ≤ 1)
    (y : Real.exp 1 * q.a^(j+1+1) ≤ q.a^(j+1)) :
    Shield q r t w j ((coreCut o M B).applyK s T) z₀ := by
  intro D A h
  refine (average_gap _ v _ l (charge_pos _ _ _).le
    (mul_nonneg (charge_pos _ _ _).le (pow_pos q.pos _).le) e
    (b.bill a u c₀ p h v)).trans ?_
  rw [mul_assoc,mul_comm _ (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left y (charge_pos _ _ _).le

lemma Shield.done (b : Shield q r t w j F z₀) :
    ‖z₀ - ∫ U, F U ∂prior N‖ ≤ q.a^(j+1) := by
  simpa only [inspect,hit,Comparison.Test.sure,prod_const_one,one_smul,card_empty,surcharge,
    mul_zero,pow_zero,inv_one,one_mul] using b _ _ (all_mild N r t)

end YMCS.Marked.Shell.LocalPhase
end
