import CloverCovariance

/-! Half-turn selection rules. Every off-diagonal one-point function vanishes
on every rectangular mesh, without taking a limit or replacing the determinant. -/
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
open scoped ComplexConjugate
namespace Half
variable (k₀ : Axis)

def parity (p : Label) : ℂ := if (p.val.1=k₀ ↔ p.val.2=k₀) then 1 else -1

lemma Y_mirror (U : Field N) (x : Site N) (p : Label) (β : ℝ) :
    Y β (rotateLinks k₀ U) x p = parity k₀ p * Y β U (mirror k₀ x) p := by
  by_cases a : p.val.1=k₀ <;> by_cases b : p.val.2=k₀ <;>
    simp [Y,clover_mirror,parity,a,b]

lemma factor_out (β : ℝ) (k : ℤ) (f : Field N → ℂ) (a : ℂ) :
    expectation β k (fun U => a*f U) = a * expectation β k f := by
  unfold expectation
  simp_rw [mul_left_comm (density β k _) a,integral_const_mul,mul_div_assoc]

theorem target_parity (β : ℝ) (k : ℤ) (x : Site N) (p : Label) :
    target β k p x = parity k₀ p * target β k p x := by
  conv_lhs =>
    unfold target
    rw [same_expectation (rotate_law k₀) (fun U => density_mirror k₀ U β k) _
      (Y_continuous β x p)]
  simp only [Y_mirror]
  rw [factor_out,← target_const β k p (mirror k₀ x) x]
  rfl

theorem off_diag (β : ℝ) (k : ℤ) (x : Site N) (p : Label) (h : p.val.1 ≠ p.val.2) :
    target β k p x = 0 := by
  have e := target_parity p.val.1 β k x p
  simp only [parity,h.symm,iff_false,not_true_eq_false,if_false,neg_one_mul] at e
  linear_combination (1/2 : ℂ) * e

theorem off_single (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N)
    (h : p.val.1 ≠ p.val.2) : single a β k m p x = 0 := by
  have z : center β k m p = 0 := off_diag β k (0 : Site (cube m)) p h
  rw [single,off_diag β k x p h,z,sub_self,zero_div]

lemma Q_mirror (U : Field N) (x : Site N) (p : Label) (a β : ℝ) (k : ℤ) (m : ℕ+) :
    Q a β k m p x (rotateLinks k₀ U) =
      parity k₀ p * Q a β k m p (mirror k₀ x) U := by
  have z : center β k m p = parity k₀ p * center β k m p :=
    target_parity k₀ β k (0 : Site (cube m)) p
  unfold Q
  rw [Y_mirror,← mul_div_assoc,mul_sub,← z]

theorem mirror_moment (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Fin n → Label) (x : Fin n → Site N) :
    moment a β k m p x =
    (∏ j, parity k₀ (p j)) * moment a β k m p (fun i => mirror k₀ (x i)) := by
  have h : Continuous (fun U => ∏ i, Q a β k m (p i) (x i) U) :=
    continuous_finsetProd _ fun i _ =>
      ((Y_continuous β (x i) (p i)).sub continuous_const).div_const _
  unfold moment
  rw [same_expectation (rotate_law k₀) (fun U => density_mirror k₀ U β k) _ h]
  simp only [Q_mirror,Finset.prod_mul_distrib]
  rw [factor_out]

theorem odd_zero (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Fin n → Label) (x : Fin n → Site N)
    (v : Site N) (fixed : ∀ j, mirror k₀ (x j) + v = x j)
    (odd : (∏ j, parity k₀ (p j)) = -1) : moment a β k m p x = 0 := by
  have q := mirror_moment k₀ a β k m p x
  rw [odd,neg_one_mul,moment_shift v a β k m p (fun i => mirror k₀ (x i)),
    show (fun i => mirror k₀ (x i) + v) = x from funext fixed] at q
  linear_combination (1/2 : ℂ) * q

theorem off_reading (g : ℝ) (k : ℤ) (p : Fin 1 → Label) (o : Observation R 1)
    (h : (p 0).val.1 ≠ (p 0).val.2) : reading g k p o = 0 := by
  apply odd_zero (p 0).val.1 _ _ _ _ _ _ (o.node 0 - mirror (p 0).val.1 (o.node 0))
  · intro j
    rw [Subsingleton.elim j 0]
    abel
  simp [parity,h.symm]

theorem off_limit (g : ℝ) (k : ℤ) (hR : 0 < R) (p : Fin 1 → Label)
    (h : (p 0).val.1 ≠ (p 0).val.2) :
    Returns (fieldNode (R := R)) (reading g k p) (separated 1) (fun _ => 0) := by
  refine ⟨continuousOn_const,fun X hx => ⟨field_samples hR X hx,?_⟩⟩
  exact tendsto_const_nhds.congr fun o => (off_reading g k p o h).symm

end Half

end YMCS.Marked
end
