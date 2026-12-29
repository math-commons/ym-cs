import CellMoment

/-!
# Factoring both coarse mismatch terms on weighted forward differences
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


def faceAt (i j e : Axis) (x : Site M) := incidence (((x,i),e),j)

lemma increment (p : Setup l τ k) (y z : Site M) (i j e : Axis) :
    Paid p y (faceAt i j e (y+z) - faceAt i j e y)
      (spanAt y z * Real.exp (p.s₂.r * spanAt y z)) := by
  rw [spanAt,dist_comm]
  refine paid_path (faceAt i j e) y (y+z) ?_
  intro x u h
  apply (elementary p y u (((x,i),e),j)).mono
  change Real.exp (p.s₂.r * dist (locate y) (locate x)) ≤ _
  rw [dist_comm (locate y)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h p.s₂.disk.data.pos.le)

def curlTerm (y : Site M) (i j e : Axis) :=
  ∑ h, ∑ z, (kernel D z j h).re • (faceAt i h e (y+z) - faceAt i h e y)

lemma curlTerm_apply (y : Site M) (i j e : Axis) (v : AngleSlot M) :
    curlTerm D y i j e v = variation D (probe v e) y i j := by
  simp only [curlTerm,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    variation,probe_curl,faceAt]

lemma paid_coarse (pg : 0 < γ) (pj : 0 < J) (hr : p.s₂.r ≤ γ/4)
    (w : VacuumDensity.Bound D γ J) (y : Site M) (i j e : Axis) :
    Paid p y (curlTerm D y i j e) (moment γ J) := by
  refine Paid.mono ?_ (moment_bound D pg pj hr w y j)
  exact paid_sum _ _ _ fun h _ => paid_sum _ _ _ fun z _ => (increment p y z i h e).scale _

theorem paid_drift (pg : 0 < γ) (pj : 0 < J) (hr : p.s₂.r ≤ γ/4)
    (w : VacuumDensity.Bound D γ J) (y : Site M) (i j e : Axis) :
    Paid p y (diff (drift D) (((y,i),e),j)) (moment γ J + moment γ J) := by
  have h : diff (drift D) (((y,i),e),j) = curlTerm D y i j e - curlTerm D y j i e := by
    funext v
    rw [Pi.sub_apply,curlTerm_apply,curlTerm_apply,drift_curl]
  rw [h]
  exact (paid_coarse D pg pj hr w y i j e).sub (paid_coarse D pg pj hr w y j i e)

#print axioms increment
#print axioms curlTerm_apply
#print axioms paid_coarse
#print axioms paid_drift

end YMCS.Descent.Stokes
