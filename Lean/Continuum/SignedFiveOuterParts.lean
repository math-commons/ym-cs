import SignedFiveCollectSite
import SignedFiveBasis
/-! Expand a complex observable on the actual exterior using its bounded coordinate masks. -/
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

variable {z : Fin n → Site N} {v : Fin n → Probe} {H : Fin n → Field N → ℂ}

lemma outer_parts (h : ∀ j, Box r (H j)) (z : Fin n → Site N) (β : ℝ) (k : ℤ) (t : ℝ) :
    outerMoment β k t (scatter z H) =
      ∑ a, blend a * outerMoment β k t (spoke z (chosenPart h a)) := by
  let X := exterior N t
  have e : (fun U => X.w U • (density β k U * scatter z H U)) = fun U =>
      ∑ a, blend a * (X.w U • (density β k U * spoke z (chosenPart h a) U)) := by
    funext U
    rw [all_parts h,mul_sum,Finset.smul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [Complex.real_smul,Complex.real_smul]
    ring
  rw [outerMoment,signedEvent,e,integral_finsetSum _ (fun a _ =>
    (test_integrable _ (integ β k (spoke_meas z (chosenPart h a)) (spoke_small z _))
      X).const_mul (blend a)),Finset.sum_div]
  simp only [outerMoment,signedEvent,integral_const_mul,mul_div_assoc]
  rfl

end YMCS.Marked.Shell.LocalPhase
end
