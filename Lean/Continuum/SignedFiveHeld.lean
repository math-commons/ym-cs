import SignedFiveGuardedProd
/-! The common-noise representation for an arbitrary joint cut. -/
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

def held (D : Cut o M) (W : Field M) (U : Field (Cells.fine o M)) : ℂ :=
  D.accept U (W * Vacuum.predict o M U)

def heldRead (β : ℝ) (k : ℤ) (D : Cut o M) (J : Field (Cells.fine o M) → ℂ) (W : Field M) :=
  Torus.expectation β k (fun U => J U * held D W U)

lemma held_meas (D : Cut o M) (W : Field M) : Measurable (held D W) :=
  Complex.continuous_ofReal.measurable.comp (D.meas.comp
    (measurable_id.prodMk (measurable_const.mul (meas_predict o M))))

lemma held_small (D : Cut o M) (W : Field M) (U : Field (Cells.fine o M)) :
    ‖held D W U‖ ≤ 1 := by
  rw [held,Complex.norm_real,Real.norm_of_nonneg (D.lo _ _)]
  exact D.hi _ _

lemma held_rest (β : ℝ) (k : ℤ) (D : Cut o M) (W : Field M)
    {J : Field (Cells.fine o M) → ℂ} (a : Measurable J) (b : ∀ U, ‖J U‖ ≤ 1) :
    heldRead β k D.reject J W = Torus.expectation β k J - heldRead β k D J W := by
  have i := integ β k (F:=fun U => J U * held D W U)
    (a.mul (held_meas D W)) (fun U => by
      rw [norm_mul]; exact mul_le_one₀ (b U) (norm_nonneg _) (held_small _ _ _))
  rw [heldRead,heldRead,Torus.expectation,Torus.expectation,Torus.expectation,← sub_div,
    ← integral_sub (integ β k a b) i]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [held,Cut.reject,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end YMCS.Marked.Shell.LocalPhase
end
