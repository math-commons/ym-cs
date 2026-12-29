import CloverShellRotorDense
/-! Transport the same spatial weight through noncommuting matrix products and inverses. -/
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

variable {w : ι → ℝ} {b : ℝ}
def LocalEntries (μ : Measure (ι → E)) (w : ι → ℝ) (b : ℝ) (X : (ι → E) → Block) (p : ℝ) :=
  ∀ i j, LocPrice μ univ w b (fun x => X x i j) p

lemma LocalEntries.link (μ : Measure (ι → E)) (w : ι → ℝ) (b : ℝ) (U : SU) :
    LocalEntries μ w b (fun _ => U.val) 1 := fun i j => LocPrice.constant _ _ _ _ (entry_le U.property i j)

lemma LocalEntries.mono (u : LocalEntries μ w b X p) (h : p ≤ q) : LocalEntries μ w b X q :=
  fun i j => (u i j).mono h

lemma LocalEntries.add (u : LocalEntries μ w b X p) (v : LocalEntries μ w b Y q) : LocalEntries μ w b (X+Y) (p+q) :=
  fun i j => (u i j).add (v i j)

lemma LocalEntries.sub (u : LocalEntries μ w b X p) (v : LocalEntries μ w b Y q) : LocalEntries μ w b (X-Y) (p+q) :=
  fun i j => (u i j).sub (v i j)

lemma LocalEntries.mul (u : LocalEntries μ w b X p) (v : LocalEntries μ w b Y q) : LocalEntries μ w b (X*Y) (2*(p*q)) := by
  intro i j
  simp only [Pi.mul_apply,mul_apply,Fin.sum_univ_two,two_mul]
  exact ((u i 0).mul (v 0 j)).add ((u i 1).mul (v 1 j))

lemma LocalEntries.trace (u : LocalEntries μ w b X p) : LocPrice μ univ w b (fun x => (X x).trace) (2*p) := by
  simp only [Matrix.trace,diag_apply,Fin.sum_univ_two,two_mul]
  exact (u 0 0).add (u 1 1)
variable {f g : (ι → E) → SU} {u v : SU} {d : ℝ}

def WordMotion (μ : Measure (ι → E)) (w : ι → ℝ) (b : ℝ) (d p : ℝ) (f : (ι → E) → SU) (u : SU) :=
  LocalEntries μ w b (fun x => (f x).val - u.val) (p*d)

lemma WordMotion.inv (a : WordMotion μ w b d p f u) :
    WordMotion μ w b d p (fun x => (f x)⁻¹) u⁻¹ := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inv_adjugate,adjugate_fin_two]
  · exact a 1 1
  · simpa [Pi.neg_def,sub_eq_add_neg,add_comm] using (a 0 1).neg
  · simpa [Pi.neg_def,sub_eq_add_neg,add_comm] using (a 1 0).neg
  · exact a 0 0

lemma WordMotion.full (a : WordMotion μ w b d p f u) :
    LocalEntries μ w b (fun x => (f x).val) (p*d + 1) := by
  have h := LocalEntries.add a (LocalEntries.link μ w b u)
  rw [show (fun x => (f x).val - u.val) + (fun _ => u.val) = (fun x => (f x).val)
    by funext x; exact sub_add_cancel _ _] at h
  exact h

lemma WordMotion.mul (a : WordMotion μ w b d p f u) (b₀ : WordMotion μ w b d q g v) (z : d ≤ 1) (w₀ : 0 ≤ q) :
    WordMotion μ w b d (2*(p*(q+1)+q)) (fun x => f x * g x) (u*v) := by
  have t := b₀.full.mono (add_le_add_left (mul_le_of_le_one_right w₀ z) 1)
  have h := (LocalEntries.mul a t).add ((LocalEntries.link μ w b u).mul b₀)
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
