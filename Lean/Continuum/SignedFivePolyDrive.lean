import SignedFivePolyResponse
/-! Finite-volume differential identity at arbitrary order and every integer level. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

lemma drive_continuous (k : ℤ) (a : 0 < b) (v₀ : Continuous F) :
    ContinuousAt (polyDrive k x p S F) b := by
  have y : ContinuousAt (centerDrive k x p S F) b :=
    tendsto_finsetSum (f:=fun i b => meanDrive k (x i) (p i) b *
      polyWord k x p (S.erase i) F b) S fun i _ =>
        ((meanDrive_cont k (x i) (p i) a).mul (poly_cont (x:=x) (p:=p) (S:=S.erase i) k a v₀)).tendsto
  exact (((poly_cont k a v₀).mul (total_cont N k a)).sub
    (poly_cont k a (attached_cont v₀))).sub y

theorem drive_derivative (k : ℤ) (a : 0 < b) (v₀ : Continuous F)
    (g₀ : ∀ U, ‖F U‖ ≤ 1) :
    HasDerivAt (polyWord k x p S F) (polyDrive k x p S F b) b := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    unfold polyDrive centerDrive lawDrive polyWord
    simp only [prod_empty,mul_one,sum_empty,sub_zero]
    exact mean_slope a k v₀.measurable g₀
  | @insert i S e ih =>
    have y := ih (F:=fun U => baseY (x i) (p i) U * F U)
      ((base_cont _ _).mul v₀) (fun U => by
        rw [norm_mul]
        exact mul_le_one₀ (base_le _ _ _) (norm_nonneg _) (g₀ U))
    have l := y.sub ((meanDrive_deriv k (x i) (p i) a).mul (ih v₀ g₀))
    rw [show polyWord k x p (insert i S) F = _ from funext (peel_mean
        (x:=x) (p:=p) i e v₀ k),polyDrive,peel_law e v₀,peel_centers e v₀]
    apply l.congr_deriv
    unfold polyDrive
    ring

end YMCS.Marked.Shell.LocalPhase
end
