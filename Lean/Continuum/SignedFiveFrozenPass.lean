import SignedFiveSplitNoise
/-! Exact signed integral of the complement of the passing product. -/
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
lemma frozen_meas (o : ℕ+) (W : Field M) (g : Comparison.Test M) :
    Measurable (frozen o W g) :=
  Complex.continuous_ofReal.measurable.comp (g.meas.comp (measurable_const.mul (meas_predict o M)))

lemma frozen_small (o : ℕ+) (W : Field M) (g : Comparison.Test M) (U : Field (Cells.fine o M)) :
    ‖frozen o W g U‖ ≤ 1 := by
  rw [frozen,Complex.norm_real,Real.norm_of_nonneg (g.lo _)]
  exact g.hi _

lemma fixed_rest (β : ℝ) (k : ℤ) (W : Field M) (g : Comparison.Test M)
    {J : Field (Cells.fine o M) → ℂ} (a : Measurable J) (b : ∀ U, ‖J U‖ ≤ 1) :
    fixedRead β k g.rest J W = Torus.expectation β k J - fixedRead β k g J W := by
  have i := integ β k (F:=fun U => J U * frozen o W g U) (a.mul (frozen_meas o W g)) (fun U => by
    rw [norm_mul]; exact mul_le_one₀ (b U) (norm_nonneg _) (frozen_small _ _ _ _))
  rw [fixedRead,fixedRead,Torus.expectation,Torus.expectation,Torus.expectation,← sub_div,
    ← integral_sub (integ β k a b) i]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [frozen,Comparison.Test.rest,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end YMCS.Marked.Shell.LocalPhase
end
