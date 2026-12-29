import SignedFiveLock
/-! The signed identity for an arbitrary integrable incoming density. -/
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

def payIn (P : Cut o M) (s : ℝ) (g : Comparison.Test M)
    (T : Field (Cells.fine o M) → ℂ) (U : Field (Cells.fine o M)) (V : Field M) :=
  fixedKernel P s g U V * T U

lemma pay_int (P : Cut o M) (a : 0 ≤ s) (g : Comparison.Test M)
    (h : Integrable T (prior _)) :
    Integrable (Function.uncurry (payIn P s g T)) ((prior (Cells.fine o M)).prod (prior M)) :=
  (h.comp_fst (prior M)).bdd_smul _ (fixed_meas P s g).aestronglyMeasurable
    (Eventually.of_forall fun x => gate_bdd o a (pairTest (cutRow P x.1) g) x.1 x.2)

theorem inspect_apply (P : Cut o M) (a : 0 ≤ s) (g : Comparison.Test M)
    (h : Integrable T (prior _)) :
    inspect (P.applyK s T) g =
      ∫ V, (weightAt o s V:ℂ) * inspect T (lock P g (noise o V)) ∂prior M := by
  have e (U : Field (Cells.fine o M)) :
      (Comparison.Test.back P a g).w U • T U = ∫ V, payIn P s g T U V ∂prior M := by
    rw [Complex.real_smul,fixed_row,← integral_mul_const]
    rfl
  rw [inspect,Comparison.Test.adjoint P g a h]
  simp_rw [e]
  rw [integral_integral_swap (pay_int P a g h)]
  refine integral_congr_ae (.of_forall fun V => ?_)
  simp only [inspect,← integral_const_mul,Complex.real_smul,payIn,fixedKernel,mul_assoc]

end YMCS.Marked.Shell.LocalPhase
end
