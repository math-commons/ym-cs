import SignedFiveAllNoise
/-! The four real masks can be expanded under any additional bounded weight. -/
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

variable {A : Fin n → Field (Cells.fine o M) → ℂ} {z₀ : Fin n → Site (Cells.fine o M)}

lemma with_weight (β : ℝ) (k : ℤ) (X : Comparison.Test N) {F : Field N → ℂ}
    (a : Measurable F) (b : ∀ U, ‖F U‖ ≤ 1) :
    Integrable (fun U => density β k U * (F U * (X.w U:ℂ))) (prior N) := by
  refine integ _ _ (a.mul (Complex.continuous_ofReal.measurable.comp X.meas)) ?_
  intro U
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (X.lo _)]
  exact mul_le_one₀ (b _) (X.lo _) (X.hi _)

lemma weighted_parts (X : Comparison.Test N) {H : Fin n → Field N → ℂ}
    (h : ∀ j, Box r (H j)) (z : Fin n → Site N) (β : ℝ) (k : ℤ) :
    Torus.expectation β k (fun U => scatter z H U * (X.w U:ℂ)) =
      ∑ a, blend a * Torus.expectation β k (fun U => spoke z (chosenPart h a) U * (X.w U:ℂ)) := by
  have e : (fun U => density β k U * (scatter z H U * (X.w U:ℂ))) = fun U =>
      ∑ a, blend a * (density β k U * (spoke z (chosenPart h a) U * (X.w U:ℂ))) := by
    funext U
    rw [all_parts h,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [Torus.expectation,e,integral_finsetSum _ (fun a _ =>
    (with_weight β k X (spoke_meas z (chosenPart h a)) (spoke_small z _)).const_mul (blend a)),
    Finset.sum_div]
  simp only [Torus.expectation,integral_const_mul,mul_div_assoc]

lemma outgoing_parts (g : Comparison.Test M) (h : ∀ j, Box r (A j))
    (z : Fin n → Site (Cells.fine o M)) (β : ℝ) (k : ℤ) {s : ℝ} (p : 0 ≤ s) :
    outgoing β k s g (scatter z A) =
      ∑ a, blend a * outgoing β k s g (spoke z (chosenPart h a)) := by
  rw [adjoint_price _ _ p _ (scatter_meas (fun i => (h i).meas))
    (scatter_small (fun i => (h i).small)),weighted_parts _ h]
  refine sum_congr rfl fun a _ => ?_
  rw [adjoint_price _ _ p _ (spoke_meas _ _) (spoke_small _ _)]

end YMCS.Marked.Shell.LocalPhase
end
