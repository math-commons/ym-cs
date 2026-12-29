import SignedFiveLockFubini
/-! Measure the difference from the same complex target at every depth. -/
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

lemma locked_int (P : Cut o M) (a : 0 ≤ s) (g : Comparison.Test M)
    (h : Integrable T (prior _)) :
    Integrable (fun V => (weightAt o s V:ℂ) * inspect T (lock P g (noise o V))) (prior M) := by
  refine (pay_int P a g h).integral_prod_right.congr (.of_forall fun V => ?_)
  simp only [Function.uncurry,inspect,← integral_const_mul,Complex.real_smul,payIn,
    fixedKernel,mul_assoc]

theorem lock_gap (P : Cut o M) (a : 0 ≤ s) (g : Comparison.Test M)
    (h : Integrable T (prior _)) (z : ℂ) :
    z - inspect (P.applyK s T) g =
      ∫ V, (weightAt o s V:ℂ) * (z - inspect T (lock P g (noise o V))) ∂prior M := by
  simp_rw [mul_sub (weightAt o s _:ℂ)]
  have f : Integrable (fun V => (weightAt o s V:ℂ) * z) (prior M) :=
    (weight_int o s M).ofReal.mul_const z
  rw [integral_sub f (locked_int P a g h),
    integral_mul_const,integral_complex_ofReal,weight_mass,Complex.ofReal_one,one_mul,
    inspect_apply P a g h]

theorem average_gap (P : Cut o M) (a : 0 ≤ s) (g : Comparison.Test M)
    (h : Integrable T (prior _)) (b : 0 ≤ K) (u : 0 ≤ c) (e : K*noiseCost M s ρ ≤ 1)
    (d : ∀ W, ‖z₀ - inspect T (lock P g W)‖ ≤ c*premium K s ρ W) :
    ‖z₀ - inspect (P.applyK s T) g‖ ≤ c * Real.exp 1 := by
  rw [lock_gap P a g h z₀]
  have v := mul_le_mul_of_nonneg_left (paid_limit o M b e) u
  rw [← integral_const_mul] at v
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ v)
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((paid_int _ _ _ _ _).const_mul _) (.of_forall fun V => ?_)
  change ‖(weightAt o s V:ℂ) * (z₀ - inspect T (lock P g (noise o V)))‖ ≤ c * paidNoise o K s ρ V
  rw [paidNoise,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nn _ _ _),
    mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (d _) (weight_nn _ _ _)

end YMCS.Marked.Shell.LocalPhase
end
