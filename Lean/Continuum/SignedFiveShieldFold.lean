import SignedFiveShield
/-! A uniform estimate at fixed noise, including a failed global guard. -/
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

theorem Shield.conditional
    (b : Shield q (distanceIn o r) (portion o*t) w j T z₀)
    (a : q.a ≤ 1) (u : 1 ≤ r) (c₀ : 0 ≤ t) (p : t ≤ MarkFlow.radius B)
    (h : Mild r t D A) (W : Field M) :
    ‖z₀ - inspect T (lock (coreCut o M B) (hit A univ) W)‖ ≤
      surcharge q w (D.card + (volumeSlots r+1)*(rough W (portion o*t)).card) * q.a^(j+1) := by
  have f (U : Field (Cells.fine o M)) :
      (lock (coreCut o M B) (hit A univ) W).w U =
      if quiet W (MarkFlow.radius B) then (hit (foldAt o W B A) univ).w U else 0 :=
    fold_exact A U W (c₀.trans p)
  by_cases e : quiet W (MarkFlow.radius B)
  · simp only [inspect,f,if_pos e]
    exact (b _ _ (h.fold u o W c₀ p)).trans
      (mul_le_mul_of_nonneg_right (charge_mono a (exposure_cost _ _ _ _ _)) (pow_pos q.pos _).le)
  simp only [inspect,f,if_neg e,zero_smul,integral_zero,sub_zero]
  apply b.price.trans
  apply mul_le_mul_of_nonneg_right _ (pow_pos q.pos _).le
  apply charge_mono a
  have v : ¬quiet W (portion o*t) := fun d => e fun i =>
    (d i).trans ((mul_le_of_le_one_left c₀ (fraction_small o)).trans p)
  have z := not_quiet v
  exact Nat.le_add_left_of_le (Nat.mul_pos (Nat.succ_pos _) z)

def walkFee (q : Mesh 1) (r w : ℕ) := surcharge q w (volumeSlots r+1)

lemma Shield.bill (b : Shield q (distanceIn o r) (portion o*t) w j T z₀)
    (a : q.a ≤ 1) (u : 1 ≤ r) (c₀ : 0 ≤ t) (p : t ≤ MarkFlow.radius B)
    (h : Mild r t D A) (v : 0 ≤ s) (W : Field M) :
    ‖z₀ - inspect T (lock (coreCut o M B) (hit A univ) W)‖ ≤
      (surcharge q w D.card * q.a^(j+1)) * premium (walkFee q r w) s (portion o*t) W := by
  refine (b.conditional a u c₀ p h W).trans ?_
  rw [charge_join,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (premium_covers v (charge_pos _ _ _).le _ _)
    (mul_nonneg (charge_pos _ _ _).le (pow_pos q.pos _).le)

end YMCS.Marked.Shell.LocalPhase
end
