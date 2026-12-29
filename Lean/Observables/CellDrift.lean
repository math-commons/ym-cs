import CellSymbol

/-!
# Forward differences of the Schur drift are sums of curl increments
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


abbrev RealLinks (M : Shape) := Site M → Axis → ℝ

def force (u : RealLinks M) (y : Site M) (j : Axis) :=
  ∑ h, ∑ z, (kernel D z j h).re * u (y + z) h

def variation (u : RealLinks M) (y : Site M) (i j : Axis) :=
  ∑ h, ∑ z, (kernel D z j h).re *
    (Ward.Path.curl u (y + z) i h - Ward.Path.curl u y i h)

lemma subtract_base (u : RealLinks M) (y : Site M) (i j : Axis) :
    variation D u y i j =
      ∑ h, ∑ z, (kernel D z j h).re * Ward.Path.curl u (y + z) i h := by
  simp only [variation,mul_sub,sum_sub_distrib,← sum_mul,mean_zero,zero_mul,
    sub_zero]

lemma recover_change (u : RealLinks M) (y : Site M) (i j : Axis) :
    force D u (y + Prediction.d M i) j - force D u y j = variation D u y i j := by
  have t := gradient_zero D j (fun z => u (y+z) i)
  rw [subtract_base,← add_zero (∑ h, ∑ z, (kernel D z j h).re * Ward.Path.curl u (y + z) i h),
    ← t]
  simp only [force,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun h _ => sum_congr rfl fun z _ => ?_
  rw [Ward.Path.curl,add_right_comm y (Prediction.d M i) z,← add_assoc]
  ring

theorem force_curl (u : RealLinks M) (y : Site M) (i j : Axis) :
    Ward.Path.curl (force D u) y i j = variation D u y i j - variation D u y j i := by
  rw [← recover_change,← recover_change,Ward.Path.curl]
  abel

def probe (v : AngleSlot M) (k : Axis) : RealLinks M :=
  fun y j => (Pi.single ((y,j),k) (1:ℝ) : Row M) v

lemma probe_force (v : AngleSlot M) (k : Axis) (y : Site M) (i : Axis) :
    force D (probe v k) y i = drift D ((y,i),k) v := by
  obtain ⟨⟨w,j⟩,c⟩ := v
  rw [force,sum_eq_single j]
  · rw [sum_eq_single (w-y)]
    · by_cases t : c = k <;> simp [probe,drift,Axial.actionRow,t]
    · intro z _ hz
      have g : w ≠ y+z := fun e => hz (by rw [e,add_sub_cancel_left])
      simp [probe,g]
    simp
  · intro h _ hh
    simp [probe,Ne.symm hh]
  simp

lemma probe_curl (v : AngleSlot M) (k : Axis) (y : Site M) (i j : Axis) :
    Ward.Path.curl (probe v k) y i j = incidence (((y,i),k),j) v := by
  rfl

theorem drift_curl (v : AngleSlot M) (k : Axis) (y : Site M) (i j : Axis) :
    diff (drift D) (((y,i),k),j) v =
      variation D (probe v k) y i j - variation D (probe v k) y j i := by
  rw [← force_curl,Ward.Path.curl]
  simp only [probe_force]
  rfl

#print axioms subtract_base
#print axioms recover_change
#print axioms force_curl
#print axioms probe_force
#print axioms probe_curl
#print axioms drift_curl

end YMCS.Descent.Stokes
