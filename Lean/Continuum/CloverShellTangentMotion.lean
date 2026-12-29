import CloverShellTangentTogether
/-! Inverse links and products propagate a small displacement cost through SU(2) words. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace E]
    {μ : Measure (ι → E)} {p q : ℝ} {X Y : (ι → E) → Block}

variable {f g : (ι → E) → SU} {u v : SU} {d : ℝ}

def Motion (μ : Measure (ι → E)) (d p : ℝ) (f : (ι → E) → SU) (u : SU) :=
  Entries μ (fun x => (f x).val - u.val) (p*d)

lemma Motion.inv (a : Motion μ d p f u) :
    Motion μ d p (fun x => (f x)⁻¹) u⁻¹ := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inv_adjugate,adjugate_fin_two]
  · exact a 1 1
  · simpa [Pi.neg_def,sub_eq_add_neg,add_comm] using (a 0 1).neg
  · simpa [Pi.neg_def,sub_eq_add_neg,add_comm] using (a 1 0).neg
  · exact a 0 0

lemma Motion.full (a : Motion μ d p f u) :
    Entries μ (fun x => (f x).val) (p*d + 1) := by
  have h := Entries.add a (Entries.link μ u)
  rw [show (fun x => (f x).val - u.val) + (fun _ => u.val) = (fun x => (f x).val)
    by funext x; exact sub_add_cancel _ _] at h
  exact h

lemma Motion.mul (a : Motion μ d p f u) (b : Motion μ d q g v) (z : d ≤ 1) (w : 0 ≤ q) :
    Motion μ d (2*(p*(q+1)+q)) (fun x => f x * g x) (u*v) := by
  have t := b.full.mono (add_le_add_left (mul_le_of_le_one_right w z) 1)
  have h := (Entries.mul a t).add ((Entries.link μ u).mul b)
  have e : (fun x => (f x).val - u.val) * (fun x => (g x).val) +
      (fun _ => u.val) * (fun x => (g x).val - v.val) =
      (fun x => (f x*g x).val - (u*v).val) := by
    funext x
    change ((f x).val - u.val) * (g x).val + u.val * ((g x).val - v.val) =
      (f x).val * (g x).val - u.val * v.val
    rw [sub_mul,mul_sub,sub_add_sub_cancel]
  rw [e] at h
  exact h.mono (by apply le_of_eq; ring)

end
end YMCS.Torus.Vacuum.Comparison
