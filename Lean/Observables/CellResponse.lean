import CellPrediction

/-!
# The exact comparison on each column of the actual stationary response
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


def forecast (B : Branch l M β τ F) (z : AngleSlot M) : Row M :=
  Axial.predictionAt B z.1.1 z.1.2 z.2

def drift (C : Schur.Cov M) (z : AngleSlot M) : Row M :=
  Axial.actionRow C z.1.1 z.1.2 z.2

def sheet (l : ℕ+) (y : Site M) (i j : Axis) (f : Site (fine l M) → ℝ) :=
  (Fintype.card (Seeds l):ℝ)⁻¹ * ∑ r : Seeds l, ∑ q ∈ range l.val, ∑ p ∈ range l.val,
    f (location y i j r q p)

lemma response_curl (B : Branch l M β τ F) (y : Site M)
    (i j k : Axis) (v : AngleSlot M) :
    diff (forecast B) (((y,i),k),j) v =
      sheet l y i j (fun x => diff (unrotated B) (((x,i),k),j) v) := by
  have h := congrArg Complex.re (prediction (Axial.focus B k v) y i j)
  have e (z : ℂ) : ((Fintype.card (Seeds l):ℂ)⁻¹ * z).re =
      (Fintype.card (Seeds l):ℝ)⁻¹ * z.re := by
    rw [← Complex.re_ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [e] at h
  simp only [Complex.re_sum] at h
  simp only [sheet,focus_apply]
  rw [← h]
  simp only [diff,Ward.Path.curl,forecast,feet,
    AnalyticHistory.tail,AnalyticHistory.color,AnalyticHistory.axis,
    Pi.sub_apply,Pi.add_apply,Axial.predictionAt,curl,Complex.sub_re,Complex.add_re]

lemma response_force (ht : 0 < τ) (old : Solved τ (fine l M) β C F)
    (B : Branch l M β τ F) (z : Face M) (v : AngleSlot M) :
    diff (forecast B) z v = incidence z v - τ * diff (drift (Schur.step l M τ C)) z v := by
  simp only [diff,Ward.Path.curl,forecast,Axial.read_row B old _ _ _ ht,incidence,
    drift,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma sheet_center (l : ℕ+) (y : Site M) (i j : Axis)
    (f : Site (fine l M) → ℝ) (c : ℝ) :
    sheet l y i j (fun z => c - f z) = (l.val:ℝ)^2 * c - sheet l y i j f := by
  have h : (Fintype.card (Seeds l):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sheet,sum_sub_distrib,sum_const,card_range,card_univ,nsmul_eq_mul]
  field_simp

theorem local_balance (ht : 0 < τ) (old : Solved τ (fine l M) β C F)
    (B : Branch l M β τ F) (x : Site (fine l M)) (y : Site M)
    (i j k : Axis) (v : AngleSlot M) :
    (l.val:ℝ)^2 * diff (unrotated B) (((x,i),k),j) v =
      incidence (((y,i),k),j) v -
      τ * diff (drift (Schur.step l M τ C)) (((y,i),k),j) v +
      sheet l y i j (fun z =>
        diff (unrotated B) (((x,i),k),j) v - diff (unrotated B) (((z,i),k),j) v) := by
  rw [sheet_center,← response_curl,← response_force ht old B]
  ring

#print axioms response_curl
#print axioms response_force
#print axioms sheet_center
#print axioms local_balance

end YMCS.Descent.Stokes
