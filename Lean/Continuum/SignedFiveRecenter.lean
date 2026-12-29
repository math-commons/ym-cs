import SignedFiveWindows
/-! Normalize a bounded probe and subtract a center of controlled size. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

def offCenter (C : ℝ) (F : Field N → ℂ) (z : ℂ) (U : Field N) :=
  (F U - z)/((C+2:ℝ):ℂ)

lemma Box.centered (h : Box 7 F) (b : 1 ≤ C) {z : ℂ} (w : ‖z‖ ≤ C+1) :
    Box 7 (offCenter C F z) := by
  have d : 0 < C+2 := by linarith
  refine ⟨(h.meas.sub measurable_const).div_const _,?_,?_⟩
  · intro U
    rw [offCenter,norm_div,Complex.norm_real,Real.norm_of_nonneg d.le,div_le_one d]
    exact (norm_sub_le _ _).trans (by linarith [h.small U])
  intro U V e
  rw [offCenter,offCenter,h.localize _ _ e]

def rebase (C : ℝ) (A : Fin n → Field N → ℂ) (c : Fin n → ℂ) :=
  fun j => offCenter C (A j) (c j)

def unitAt (A : Fin n → Field N → ℂ) (p : Fin n) :=
  fun j => if j = p then (fun _ => (1:ℂ)) else A j

lemma unitAt_box (b : ∀ j, Box 7 (A j)) (p j : Fin n) : Box 7 (unitAt A p j) := by
  unfold unitAt
  split
  · exact unit_box _
  exact b _

lemma one_entry (x : Fin n → Site N) (p : Fin n) {D : Fin n → Field N → ℂ}
    (z : ℂ) (e : ∀ U, A p U - D p U = z) :
    scatter x (fun j => if j = p then A j - D j else A j) =
      fun U => z * scatter x (unitAt A p) U := by
  funext U
  unfold scatter
  rw [← mul_prod_erase _ _ (mem_univ p),← mul_prod_erase _ (fun j =>
    unitAt A p j (slide (x j-pivot N) U)) (mem_univ p)]
  simp only [if_true,Pi.sub_apply,e,unitAt,one_mul]
  exact congrArg (z * ·) (prod_congr rfl (fun j h => by simp [(mem_erase.mp h).1]))

lemma left_factor (β : ℝ) (k : ℤ) (F : Field N → ℂ) (z : ℂ) :
    expectation β k (fun U => z*F U) = z * expectation β k F := by
  have a (U : Field N) : density β k U * (z*F U) = z*(density β k U * F U) :=
    mul_left_comm _ _ _
  simp only [expectation,a,integral_const_mul,mul_div_assoc]

end YMCS.Marked.Shell.LocalPhase
end
