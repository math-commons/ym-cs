import SignedFiveViolations
/-! Sum the absolute signed cost over all certificates of a specified size. -/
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

variable {η K : ℝ}

lemma certify_bound (q : Mesh 1) (k : ℤ)
    (a : ∀ U : Field q.sides, f.f (input U) ≠ 0 → d ≤ (violations t U).card) :
    costOn q k f ≤ ∑ S ∈ certificates q.sides d, costOn q k (required S t) := by
  let T := density (beta 1 q.a) k (N:=q.sides)
  let C := certificates q.sides d
  have h := (density_integrable (N:=q.sides) (beta 1 q.a) k).norm
  unfold costOn eventCost
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [← integral_finsetSum _ (fun S _ => (query _ (required S t)).weight h)]
  refine integral_mono ((query _ f).weight h)
    (integrable_finsetSum _ fun S _ => (query _ (required S t)).weight h) (fun U => ?_)
  change ‖T U‖ * f.f (input U) ≤ ∑ S ∈ C, ‖T U‖ * (required S t).f (input U)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (certify_many U (a U)) (norm_nonneg _)

lemma cert_count (N : Shape) (d : ℕ) :
    ((certificates N d).card : ℝ) ≤ Forest.count N ^ d := by
  rw [certificates,card_powersetCard,card_univ,Forest.count]
  exact_mod_cast Nat.choose_le_pow _ _

end YMCS.Marked.Shell.LocalPhase
end
