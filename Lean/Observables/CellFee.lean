import CellDrift
import LocalLimit

/-!
# The cost of a row factored through coarse curl differences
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


def Paid (p : Setup l τ k) (y : Site M) (a : Row M) (q : ℝ) :=
  ∃ w : Change M → ℝ, rent p y rootAt w ≤ q ∧
    ∀ v, ∑ z, w z * rising z.1 z.2 v = a v

lemma Paid.mono (h : Paid p y a q) (e : q ≤ r) : Paid p y a r := by
  obtain ⟨w,t,z⟩ := h
  exact ⟨w,t.trans e,z⟩

lemma blank (p : Setup l τ k) (y : Site M) : Paid p y 0 0 := by
  exact ⟨0,by simp [rent],by simp⟩

lemma Paid.add (h : Paid p y a q) (e : Paid p y b r) : Paid p y (a+b) (q+r) := by
  obtain ⟨c,t,z⟩ := h
  obtain ⟨d,u,w⟩ := e
  refine ⟨c+d,le_trans ?_ (add_le_add t u),?_⟩
  · rw [rent,rent,rent,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (Real.exp_pos _).le
  intro v
  simp only [Pi.add_apply,add_mul,sum_add_distrib,z,w]

lemma Paid.scale (h : Paid p y a q) (c : ℝ) : Paid p y (c • a) (|c| * q) := by
  obtain ⟨w,t,z⟩ := h
  refine ⟨c • w,le_trans ?_ (mul_le_mul_of_nonneg_left t (abs_nonneg c)),?_⟩
  · simp only [rent,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum,mul_assoc,le_refl]
  intro v
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,z]

lemma Paid.neg (h : Paid p y a q) : Paid p y (-a) q := by
  simpa using h.scale (-1)

lemma Paid.sub (h : Paid p y a q) (e : Paid p y b r) : Paid p y (a-b) (q+r) := by
  rw [sub_eq_add_neg]
  exact h.add e.neg

lemma paid_sum {J : Type} (s : Finset J) (g : J → Row M) (u : J → ℝ)
    (h : ∀ j ∈ s, Paid p y (g j) (u j)) :
    Paid p y (∑ j ∈ s, g j) (∑ j ∈ s, u j) := by
  induction s using Finset.induction_on with
  | empty => simpa using blank p y
  | @insert j s e ih =>
    rw [sum_insert e,sum_insert e]
    exact (h j (mem_insert_self ..)).add (ih fun z t => h z (mem_insert_of_mem t))

lemma elementary (p : Setup l τ k) (y : Site M) (u : Axis) (f : Face M) :
    Paid p y (rising u f) (pointCost p y (feet f)) := by
  refine ⟨Pi.single (u,f) 1,?_,?_⟩
  · simp [rent,Pi.single_apply,rootAt,apply_ite abs]
  intro v
  simp [Pi.single_apply]

#print axioms Paid.mono
#print axioms blank
#print axioms Paid.add
#print axioms Paid.scale
#print axioms Paid.neg
#print axioms Paid.sub
#print axioms paid_sum
#print axioms elementary

end YMCS.Descent.Stokes
