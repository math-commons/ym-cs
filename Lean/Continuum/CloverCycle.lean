import CloverParity

/-! A specified even axis permutation, with no sign change in k. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree
namespace Cyclic

def cyc : Order := Equiv.swap 0 1 * Equiv.swap 1 2

lemma next_apply (i : Axis) : cyc i = i+1 := by fin_cases i <;> decide

lemma reflection_pair (i j : Axis) (e : i ≠ j) :
    ∃ A B : Two, A*B=1 ∧ ∀ l, A * gamma l = -(gamma (Equiv.swap i j l)) * A := by
  obtain ⟨a,b⟩ := axis_swap i j e
  let S := gamma i - gamma j
  refine ⟨S,(1/2:ℂ) • S,?_,b⟩
  have q : S*S = 1+1 := a.trans one_add_one_eq_two.symm
  rw [mul_smul_comm,q,← two_smul ℂ (1:Two),smul_smul]
  norm_num

lemma cover_cycle : ∃ A B : Two, A*B=1 ∧ ∀ i, A * gamma i = gamma (cyc i) * A := by
  obtain ⟨A,B,v,s⟩ := reflection_pair 0 1 (by decide)
  obtain ⟨C,D,w,t⟩ := reflection_pair 1 2 (by decide)
  refine ⟨A*C,D*B,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc C,w,Matrix.one_mul,v]
  intro i
  rw [Matrix.mul_assoc,t,← Matrix.mul_assoc,Matrix.mul_neg,s,Matrix.neg_mul,Matrix.neg_mul,Matrix.neg_mul,neg_neg,
    Matrix.mul_assoc]
  rfl

lemma det_cycle (U : Field N) : (dirac (axisMap cyc U)).det = (dirac U).det := by
  obtain ⟨A,B,v,s⟩ := cover_cycle
  have q : spin (N ∘ cyc) A * spin (N ∘ cyc) B = 1 := by rw [spin_mul,v,spin_one]
  have z := congrArg Matrix.det q
  rw [det_mul,det_one] at z
  have y := congrArg Matrix.det (spin_map (p := cyc) (b := false) s U)
  rw [det_mul,det_mul,det_submatrix_equiv_self,mul_comm (partner false U).det] at y
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one z) y

lemma plus (i j : Axis) : cyc (i+j) = cyc i + j := by
  rw [next_apply,next_apply,add_right_comm]

lemma energy_cycle (U : Field N) : energy (axisMap cyc U) = energy U := by
  refine Fintype.sum_equiv (turn cyc N) _ _ fun x => ?_
  refine Fintype.sum_equiv cyc _ _ fun i => ?_
  simp only [face_map,plus]

theorem density_cycle (U : Field N) (β : ℝ) (k : ℤ) :
    density β k (axisMap cyc U) = density β k U := by
  simp only [density,Torus.gauge,energy_cycle,determinant,det_cycle]

lemma turn_back (p : Order) (x : Site (N ∘ p)) (i : Axis) (s : Bool) :
    turn p N (back x i s) = back (turn p N x) (p i) s := by
  cases s
  · rfl
  have t := advance p (x - Pi.single i 1) i
  rw [step,sub_add_cancel,step] at t
  exact eq_sub_iff_add_eq.mpr t.symm

lemma turn_path (p : Order) (U : Field N) (x : Site (N ∘ p)) (i : Axis) (s : Bool) :
    path (axisMap p U) x i s = path U (turn p N x) (p i) s := by
  simp only [path,mapped,turn_back]

lemma clover_cycle (U : Field N) (x : Site (N ∘ cyc)) (i : Axis) :
    clover (axisMap cyc U) x i = clover U (turn cyc N x) (cyc i) := by
  simp only [clover,leaf,face_map,turn_back,turn_path,plus]

def diag (i : Axis) : Label := ⟨(i,i),le_rfl⟩

theorem diag_cycle (β : ℝ) (k : ℤ) (i : Axis) :
    target β k (diag i) (0 : Site (N ∘ cyc)) =
      target β k (diag (cyc i)) (0 : Site N) := by
  have e : turn cyc N 0 = 0 := by
    funext j
    obtain ⟨l,rfl⟩ := cyc.surjective j
    rw [look]
    rfl
  unfold target
  rw [same_expectation (axis_law cyc) (fun U => density_cycle U β k) _
    (Y_continuous β 0 (diag i))]
  simp only [Y,diag,clover_cycle,e]

theorem center_cycle (β : ℝ) (k : ℤ) (m : ℕ+) (i : Axis) :
    center β k m (diag i) = center β k m (diag (cyc i)) :=
  diag_cycle (N := cube m) β k i

end Cyclic

end YMCS.Marked
end
