import SignedFiveRoom
/-! A Lipschitz estimate in physical time length for all microscopic complex patches. -/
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


variable {w D : Mesh 1 → ℕ} {ε δ : ℝ}

lemma rescaled (k : ℤ) (q : Mesh 1) (d : ℕ) (δ : ℝ)
    (e : 1+6*blocks δ q ≤ (q.sides 2).val) :
    4*Real.sqrt (2*bend k q d) ≤ 16*(q.a*d) / budget k δ q d := by
  have t := blocks_pos δ q
  have b := bend_cost k q t d e
  have y : 0 ≤ bend k q d := abs_nonneg _
  rw [← abs_of_nonneg y]
  refine linear_charge (budget_pos _ _ _ _) (mul_nonneg q.pos.le (Nat.cast_nonneg _)) ?_
  rw [abs_of_nonneg y]
  refine b.trans_eq ?_
  have j := q.pos
  have g := Real.exp_pos (penalty (beta 1 q.a) k (2*blocks δ q) ((q.sides 2).val+d)
    (q.sides 0).val (q.sides 1).val)
  unfold budget price
  field_simp

theorem even_rate (k : ℤ) (h : L ∈ sizes) (a : narrow L w)
    (v : Tiny (approach thermalNode L) id D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      ChangeAt w D k (C * (o.a * D o)) o := by
  obtain ⟨δ,p,j⟩ := reserve_time h
  obtain ⟨c,r,q⟩ := budget_floor k h p v
  refine ⟨16/c,by positivity,?_⟩
  filter_upwards [fits_half h a,all_fit h a,complex_unit k h (double_narrow a) zero_lt_one,j,q]
    with o g b t f l y N F u
  refine (finite_compare k o (D o) y g b
    (fun G z => (t y G z).trans_eq (by norm_num)) u).trans ((rescaled k o (D o) δ f).trans ?_)
  rw [← div_mul_eq_mul_div]
  have w := o.pos
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) r l) (by positivity)

lemma bound_cost {A B x : ℝ} (a : 0 < A) (b : 0 < B) (z : 0 < x) (d : ℕ) (q : d ≠ 0) :
    A * (x * (1+(d:ℝ))) + B * (x * 1) ≤ (2*A+B) * (x*d) := by
  have w : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  nlinarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ A*x by positivity),
    mul_le_mul_of_nonneg_left w (show 0 ≤ B*x by positivity)]

lemma change_mono {A B : ℝ} {o : Mesh 1} (d : ChangeAt w D k A o) (e : A ≤ B) :
    ChangeAt w D k B o := fun N F f => (d N F f).trans e

lemma zero_change (k : ℤ) (o : Mesh 1) (w : Mesh 1 → ℕ) (e : D o = 0) :
    ChangeAt w D k 0 o := by
  have t : stretch o 0 = o := mesh_eq rfl rfl fun i => by rw [stretch_len]; split <;> omega
  intro N F h
  rw [e,t,sub_self,norm_zero]

end YMCS.Marked.Shell.LocalPhase
end
