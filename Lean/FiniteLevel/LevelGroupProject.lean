import LevelGroupPoint
/-!
# Taking real-linear components of the coefficients at no additional cost
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape}
  {V : Words (Free l M) α} {c : α → ℂ}
variable {T : Words ι α}

omit [Fintype ι] in
lemma Paid.smaller {d : α → ℂ} (h : Paid T c C) (k : ∀ a, ‖d a‖ ≤ ‖c a‖) :
    Paid T d C := by
  intro F i
  refine le_trans ?_ (h F i)
  apply sum_le_sum
  intro a _
  unfold due Weak.bill
  split
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k a)
      (by positivity)) (by positivity)
  exact le_rfl

omit [Fintype ι] in
lemma map_term (T : Words ι α) (L : ℂ →L[ℝ] ℂ)
    (x : ι → Colour.Triple) (a : α) :
    L (term T c (point r x) a) = term T (L ∘ c) (point r x) a := by
  let f (i : ι) (j : Axis) := (5*r)⁻¹ * (x i j)
  have eq (i j) : point r x i j = (f i j : ℂ) := by
    change (5*r)⁻¹ • Cut.inject (x i) j = _
    rw [Complex.real_smul,Cut.inject_apply]
    simp [f]
  have p : prodAt T a (point r x) = ((∏ j, f (T.loc a j) (T.color a j) : ℝ) : ℂ) := by
    simp only [prodAt,eq,Complex.ofReal_prod]
  rw [term,term,p,mul_comm (c a),← Complex.real_smul,map_smul,Complex.real_smul,mul_comm]
  rfl

theorem Paid.component (L : ℂ →L[ℝ] ℂ) (k : ∀ z, ‖L z‖ ≤ ‖z‖)
    (h : Paid V c (ε*r^2)) (he : 0 ≤ ε) (hr : 0 < r) :
    Source.Represents ε r (fun x => L (read V c (point r x))) := by
  have t : Paid V (L ∘ c) (ε*r^2) := h.smaller fun _ => k _
  obtain ⟨A,_,u,q,b,m,n,e⟩ := t.represents he hr
  refine ⟨A,inferInstance,u,q,b,m,n,?_⟩
  intro x hx
  have a := L.hasSum (summable V c (point_le hr hx) h.abs).hasSum
  exact a.tsum_eq.symm.trans ((tsum_congr (map_term V L x)).trans (e x hx))

#print axioms Paid.component

end Group

end YMCS.Level.PureGuard
