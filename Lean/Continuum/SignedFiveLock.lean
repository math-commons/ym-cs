import SignedFiveFoldedTest
import SignedFiveCoreAverage
/-! Freeze the kernel noise with an arbitrary test on the target. -/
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

def inspect (F : Field N → ℂ) (H : Comparison.Test N) :=
  ∫ U, H.w U • F U ∂prior N

def lock (P : Cut o M) (g : Comparison.Test M) (W : Field M) :
    Comparison.Test (Cells.fine o M) where
  w U := (pairTest (cutRow P U) g).w (W * Vacuum.predict o M U)
  meas := (P.meas.comp (measurable_id.prodMk (measurable_const.mul
    (meas_predict o M)))).mul (g.meas.comp (measurable_const.mul (meas_predict o M)))
  lo U := (pairTest (cutRow P U) g).lo _
  hi U := (pairTest (cutRow P U) g).hi _

def fixedKernel (P : Cut o M) (s : ℝ) (g : Comparison.Test M)
    (U : Field (Cells.fine o M)) (V : Field M) :=
  (weightAt o s V:ℂ) * ((lock P g (noise o V)).w U:ℂ)

lemma fixed_meas (P : Cut o M) (s : ℝ) (g : Comparison.Test M) :
    Measurable (Function.uncurry (fixedKernel P s g)) := by
  have a : Measurable (weightAt (M:=M) o s) :=
    ((cont_std s).measurable.comp (noise_meas o M)).div_const _
  have b : Measurable (fun x : Field (Cells.fine o M) × Field M =>
      noise o x.2 * Vacuum.predict o M x.1) :=
    ((noise_meas o M).comp measurable_snd).mul ((meas_predict o M).comp measurable_fst)
  exact (Complex.continuous_ofReal.measurable.comp (a.comp measurable_snd)).mul
    (Complex.continuous_ofReal.measurable.comp
      ((P.meas.comp (measurable_fst.prodMk b)).mul (g.meas.comp b)))

lemma fixed_row (P : Cut o M) (a : 0 ≤ s) (g : Comparison.Test M) (U : Field (Cells.fine o M)) :
    ((Comparison.Test.back P a g).w U:ℂ) = ∫ V, fixedKernel P s g U V ∂prior M := by
  have e : (Comparison.Test.back P a g).w U = (pulled o a (pairTest (cutRow P U) g)).w U := by
    simp only [pulled,Comparison.Test.back,Comparison.Test.joint,Cut.K,Cut.whole,pairTest,
      cutRow,mul_one,mul_assoc]
  rw [e]
  exact common_noise o a _ _

end YMCS.Marked.Shell.LocalPhase
end
