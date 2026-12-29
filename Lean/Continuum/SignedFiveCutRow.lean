import SignedFiveHeld
/-! Move the noise to the reference field for a cut which depends on both lattices. -/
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


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Torus.Vacuum.Slice
variable {B : ℝ}

def cutRow (D : Cut o M) (U : Field (Cells.fine o M)) : Comparison.Test M where
  w V := D.accept U V
  meas := D.meas.comp (measurable_const.prodMk measurable_id)
  lo := D.lo U
  hi := D.hi U

lemma cut_row_pulled (D : Cut o M) {s : ℝ} (p : 0 ≤ s) (U : Field (Cells.fine o M)) :
    (Comparison.Test.back D p (Comparison.Test.sure M)).w U =
      (pulled o p (cutRow D U)).w U := by
  simp only [pulled,Comparison.Test.back,Comparison.Test.joint,Cut.K,Cut.whole,
    Comparison.Test.sure,cutRow,mul_one]

lemma row_noise (D : Cut o M) {s : ℝ} (p : 0 ≤ s) (U : Field (Cells.fine o M)) :
    ((Comparison.Test.back D p (Comparison.Test.sure M)).w U:ℂ) =
      ∫ V, (weightAt o s V:ℂ) * held D (noise o V) U ∂prior M := by
  rw [cut_row_pulled]
  exact common_noise o p (cutRow D U) U

def jointWeight (D : Cut o M) (s : ℝ) (U : Field (Cells.fine o M)) (V : Field M) :=
  (weightAt o s V:ℂ) * held D (noise o V) U

lemma joint_weight_meas (D : Cut o M) (s : ℝ) :
    Measurable (Function.uncurry (jointWeight D s)) := by
  have a : Measurable (weightAt (M:=M) o s) :=
    ((cont_std s).measurable.comp (noise_meas o M)).div_const _
  exact (Complex.continuous_ofReal.measurable.comp (a.comp measurable_snd)).mul
    (Complex.continuous_ofReal.measurable.comp (D.meas.comp
      (measurable_fst.prodMk (((noise_meas o M).comp measurable_snd).mul
        ((meas_predict o M).comp measurable_fst)))))

end YMCS.Marked.Shell.LocalPhase
end
