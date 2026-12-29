import FluxRules

/-!
# The predicted row has exactly one leading coarse link
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Prediction Finset
open scoped Classical
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
variable {M : Shape} {l : ℕ+} {τ β r c b D γ J : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F}
variable {x y : Site (fine l M)} {u v : Row M} {a a' b' : ℝ}
open Axial

def Decays (Q : Schur.Cov M) (γ J : ℝ) :=
  ∀ x y i j, ‖coefficients Q (y-x) i j‖ ≤ J * Real.exp (-γ * dist (locate y) (locate x))

def total (γ J : ℝ) := J * RootCount.price 3 (γ/2) 0

lemma envelope (l : ℕ+) (r : ℝ) (y z : Site M) :
    Powers.penalty r l (Cells.start l y) z = Real.exp (r * dist (locate y) (locate z)) := by
  rw [Powers.penalty,← (Ward.Path.isometry l M).dist_eq (locate y) (locate z)]
  rfl

lemma action (l : ℕ+) (Q : Schur.Cov M) (h : Decays Q γ J)
    (pg : 0 < γ) (pj : 0 < J) (s : r ≤ γ/2) (y : Site M) (i e : Axis) :
    Split r (Cells.start l y) (actionRow Q y i e) 0 (total γ J) := by
  have t (j : Axis) (z : Site M) :
      Split r (Cells.start l y) ((coefficients Q z i j).re • incidence (((y+z,j),e),i)) 0
        (J * Real.exp (-(γ/2)*dist (locate y) (locate (y+z)))) := by
    have a := (atom r (Cells.start l y) (((y+z,j),e),i)).scale (coefficients Q z i j).re
    rw [mul_zero,envelope] at a
    refine a.mono le_rfl ?_
    have w := h y (y+z) i j
    rw [add_sub_cancel_left,dist_comm] at w
    refine (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans w)
      (Real.exp_pos _).le).trans ?_
    change J * _ * Real.exp (r * dist (locate y) (locate (y+z))) ≤ _
    rw [mul_assoc,← Real.exp_add,← add_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)) pj.le
  rw [linear_force]
  have f := many univ _ _ (fun j _ => many univ _ _ (fun z _ => t j z))
  refine f.mono le_rfl ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ pj.le
  have a := VacuumDensity.count pg y
  rw [Fintype.sum_prod_type,sum_comm] at a
  refine le_trans (le_of_eq ?_) a
  exact sum_congr rfl fun _ _ => Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl

lemma predict (ht : 0 < τ) (old : Solved τ (fine l M) β C F) (B : Branch l M β τ F)
    (h : Decays (Schur.step l M τ C) γ J) (pg : 0 < γ) (pj : 0 < J)
    (s : r ≤ γ/2) (y : Site M) (i e : Axis) :
    Split r (Cells.start l y) (predictionAt B y i e) 1 (1 + τ*total γ J) := by
  have t : Split r (Cells.start l y) (Pi.single ((y,i),e) 1) 1 1 := by
    refine ⟨Pi.single ((y,i),e) 1,0,?_,(Axial.entry i y e).le,?_,?_⟩
    · simp [Pi.single_apply,apply_ite abs]
    · simp [carries]
    simp
  rw [read_row B old _ _ _ ht]
  simpa only [add_zero] using t.sub ((action l _ h pg pj s y i e).times ht.le)

#print axioms envelope
#print axioms action
#print axioms predict

end YMCS.Descent.Flux
