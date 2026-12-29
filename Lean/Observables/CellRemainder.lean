import CellFine

/-!
# Averaging the weighted error with the normalization of the actual predictor
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}

variable {γ J μ K : ℝ}

variable {B : Branch l M β τ F} {x : Site (fine l M)}


def remainder (B : Branch l M β τ F) (x : Site (fine l M)) (i j e : Axis) : Row M :=
  (Fintype.card (Seeds l):ℝ)⁻¹ • ∑ v : Seeds l, ∑ m ∈ range l.val, ∑ n ∈ range l.val,
     (fineAt B i j e x - fineAt B i j e (location (parent l M x) i j v m n))

lemma remainder_apply (B : Branch l M β τ F) (x : Site (fine l M)) (i j e : Axis)
    (v : AngleSlot M) :
    remainder B x i j e v =
      sheet l (parent l M x) i j (fun z => fineAt B i j e x v - fineAt B i j e z v) := by
  simp only [remainder,sheet,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.sub_apply]

theorem paid_average (h : DifferenceExtension B μ K) (hk : 0 < K) (hr : p.s₂.r ≤ μ)
    (hr₁ : p.s₂.r ≤ 1) (x : Site (fine l M)) (i j e : Axis) :
    Paid p (parent l M x) (remainder B x i j e) (11 * Real.exp 8 * K) := by
  let c := 11*l.val*unitFee l K
  have b : |(Fintype.card (Seeds l):ℝ)⁻¹| *
      (∑ _v : Seeds l, ∑ _m ∈ range l.val, ∑ _n ∈ range l.val, c) =
      11 * Real.exp 8 * K := by
    have n : (Fintype.card (Seeds l):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [c,unitFee,abs_of_pos (by positivity : 0 < (Fintype.card (Seeds l):ℝ)⁻¹),
      sum_const,card_range,card_univ,nsmul_eq_mul]
    field_simp
  rw [← b]
  unfold remainder
  apply Paid.scale
  refine paid_sum _ _ _ fun v _ => paid_sum _ _ _ fun m hm => paid_sum _ _ _ fun _ hn => ?_
  exact paid_square h hk hr hr₁ x i j e v hm hn

def fee (τ γ J K : ℝ) := 11 * Real.exp 8 * K + |τ| * (moment γ J + moment γ J)

theorem face_estimate (ht : 0 < τ) (old : Solved τ (fine l M) β C F)
    (h : DifferenceExtension B μ K) (hk : 0 < K) (hr : p.s₂.r ≤ μ)
    (hr₁ : p.s₂.r ≤ 1) (pg : 0 < γ) (pj : 0 < J) (hg : p.s₂.r ≤ γ/4)
    (w : VacuumDensity.Bound (Schur.step l M τ C) γ J) :
    FaceForm p B (fee τ γ J K) := by
  intro x i j e
  have a := paid_average h hk hr hr₁ x i j e
  have d := paid_drift _ pg pj hg w (parent l M x) i j e
  obtain ⟨u,t,z⟩ := a.sub (d.scale τ)
  refine ⟨u,t,?_⟩
  intro v
  rw [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,remainder_apply,
    local_balance ht old B x (parent l M x)]
  unfold fineAt
  ring

#print axioms remainder_apply
#print axioms paid_average
#print axioms face_estimate

end YMCS.Descent.Stokes
