import SchurReal
import StretchSum

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! No covariance hypothesis at intermediate steps. Unroll the full
sequence of quadratic minima on the actual tori. Variance τ is common
to all steps in this version. -/

lemma laplacian (p : Mode M) :
    IntervalSymbol.omega (momenta p) = (momentumSq p:ℂ) := by
  rw [IntervalSymbol.omega,momentumSq,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  let x := p (Prediction.d M i)
  have n : x * conj x = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [x,p.norm_apply]
  have g := character p i
  have v : Complex.exp (-(Complex.I * momenta p i)) = conj x := by
    change _ = conj (p (Prediction.d M i))
    rw [← g,AliasStrip.u,← Complex.exp_conj]
    simp [momenta]
  rw [AliasStrip.t,v,show Complex.exp (Complex.I * momenta p i) = x from g,
    ← Complex.mul_conj]
  change 2 - x - conj x = (x-1) * conj (x-1)
  rw [map_sub,map_one]
  linear_combination -n

lemma starting {p : Mode M} (hp : p ≠ 0) (i : Axis) :
    (wilson M p i : ℂ) = Cells.bare 1 p i := by
  rw [Stretch.first_bare,Stretch.vacuum,laplacian,wilson,if_neg hp,Complex.ofReal_inv]

lemma next_diag (l : ℕ+) (τ : ℝ) (C : Cov (fine l M)) (q : Mode M) (i : Axis) :
    (step l M τ C q i:ℂ) = τ + terms l q i (fun p => C p i) := by
  rw [step,Complex.ofReal_add,Complex.ofReal_sum,terms]
  simp only [Complex.ofReal_mul,Complex.mul_conj]

def extend (a : ℕ → ℕ+) (l : ℕ+) : ℕ → ℕ+
  | 0 => 1
  | j+1 => a j * l

def formula (τ : ℝ) (n : ℕ+) (d : ℕ) (a : ℕ → ℕ+) (q : Mode M) (i : Axis) :=
  Cells.bare n q i + τ * ∑ j ∈ range d, noise (a j) q i

theorem unwind (n : ℕ+) (d : ℕ) (a : ℕ → ℕ+) (τ : ℝ) {C : Cov (fine l M)}
    (prev : ∀ p, p ≠ 0 → ∀ i, (C p i:ℂ) = formula τ n d a p i)
    {q : Mode M} (hq : q ≠ 0) (i : Axis) :
    (step l M τ C q i:ℂ) = formula τ (n*l) (d+1) (extend a l) q i := by
  have intro_step : terms l q i (fun p => (C p i:ℂ)) =
      terms l q i (fun p => Cells.bare n p i) +
      τ * ∑ j ∈ range d, terms l q i (fun p => noise (a j) p i) := by
    unfold terms
    conv_rhs => rhs; rhs; rw [sum_comm]
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    dsimp only
    rw [prev p (fiber_ne hq hp) i,formula,mul_add,← mul_sum,mul_left_comm]
  rw [next_diag,intro_step,Stretch.vacuum_product,formula,sum_range_succ']
  simp_rw [Stretch.noise_product,extend,Stretch.first_noise]
  ring

inductive Orbit (τ : ℝ) : (M : Shape) → ℝ → Cov M → Prop where
  | start (M : Shape) {β : ℝ} (hb : 0 < β) : Orbit τ M β (wilson M)
  | advance {M : Shape} {l : ℕ+} {β : ℝ} {C : Cov (fine l M)}
      (before : Orbit τ (fine l M) β C) (hl : 2 ≤ l.val) :
      Orbit τ M (β / l.val) (step l M τ C)

theorem Orbit.history {τ β : ℝ} {C : Cov M} (r : Orbit τ M β C) (ht : 0 < τ) :
    History M β C := by
  induction r with
  | start N hb => exact .start N hb
  | advance _ _ ih => exact .advance ih ht

theorem Orbit.formula_all {τ β : ℝ} {C : Cov M} (r : Orbit τ M β C) :
    ∃ (n : ℕ+) (d : ℕ) (a : ℕ → ℕ+),
      (2:ℝ)^d ≤ n.val ∧
      (∀ j ∈ range d, (2:ℝ)^j ≤ (a j).val) ∧
      ∀ p, p ≠ 0 → ∀ i, (C p i:ℂ) = formula τ n d a p i := by
  induction r with
  | start N hb =>
    refine ⟨1,0,fun _ => 1,by norm_num,by simp,?_⟩
    intro p hp i
    simpa [formula] using starting hp i
  | @advance N l β C _ hl ih =>
    obtain ⟨n,d,a,hn,ha,prior⟩ := ih
    have big : (2:ℝ) ≤ l.val := by exact_mod_cast hl
    refine ⟨n*l,d+1,extend a l,?_,?_,fun p hp i => unwind n d a τ prior hp i⟩
    · rw [pow_succ,PNat.mul_coe,Nat.cast_mul]
      exact mul_le_mul hn big (by norm_num) (by positivity)
    · rintro (_|j) hj
      · norm_num [extend]
      · rw [pow_succ,extend,PNat.mul_coe,Nat.cast_mul]
        exact mul_le_mul (ha j (by simpa using hj)) big (by norm_num) (by positivity)

/-- The earlier covariance at every nonprincipal later alias, now
obtained for an orbit of the position-space quadratic minima. -/
theorem Orbit.earlier_bound {τ β : ℝ} {b : ℕ+} {C : Cov (fine b M)}
    (r : Orbit τ (fine b M) β C) (hb : 2 ≤ b.val) (p : Mode (fine b M))
    (hm : ∃ i, IntervalSymbol.idx (label b M p) i ≠ 0) (i : Axis) :
    ‖(C p i:ℂ)‖ ≤ (3456 + 144 * ‖(τ:ℂ)‖) * IntervalSymbol.A^2 * (b.val:ℝ)^2 /
        Aliases.length (label b M p)^2 := by
  have ne : p ≠ 0 := by
    rintro rfl
    obtain ⟨j,hj⟩ := hm
    have e := equation (l := b) (M := M) 0 j
    rw [fold_zero] at e
    simp [freq,Real.pi_pos.ne'] at e
    exact hj e
  obtain ⟨n,d,a,_,ha,h⟩ := r.formula_all
  rw [h p ne i]
  exact covariance_mesh hb p hm n d a ha τ i

end
end YMCS.Torus.Schur
