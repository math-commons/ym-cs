import AspectPrices

/-!
# Recover the summable ground-energy condition from finite thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

lemma any_energy (V : Spectrum (Stress.rect P)) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d))
    (p : 0 < μ) (w : Fast (Stress.rect P) z d (pref d) μ) :
    ∀ᶠ L : ℝ in atTop, ∀ i < d, 0 < V.L L L i ∧
      |L*(log (V.L L L i) - z*(L*L))| ≤ √(108*pref d)*exp (-(μ/2)*L) := by
  filter_upwards [w.band q v V p (le_rfl : (1:ℝ) ≤ 1)] with L y
  have r : L ∈ Set.Icc L (1*L) := by simp
  intro i e
  obtain ⟨a,b⟩ := (y L r L r).1 _ e
  have c := pref_pos d
  refine ⟨a,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [sq_abs,mul_pow (√(108*pref d)),Real.sq_sqrt (by positivity),sq (exp _),← exp_add,
    show -(μ/2)*L+ -(μ/2)*L= -μ*L by ring,mul_assoc]
  unfold ShortTrace.energy at b
  linarith only [b]

lemma small_exp_sum (u : 0 < R) (p : 0 < μ) (C : ℝ) :
    Summable (fun n => C*exp (-μ*length R n)) := by
  have t : exp (-μ*R) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos p) u)
  refine Summable.mul_left C (Summable.of_nonneg_of_le (fun i => (exp_pos _).le)
    (fun i => ?_) (summable_geometric_of_lt_one (exp_pos _).le t))
  have e : (i:ℝ) ≤ 3^i := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=i)).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)
  rw [← exp_nat_mul,exp_le_exp,length]
  linarith only [mul_le_mul_of_nonneg_right e (mul_pos p u).le]

theorem UniformGround (V : Spectrum (Stress.rect P)) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) (u : 0 < R) : EnergySeries V z R := by
  obtain ⟨μ,p,w⟩ := v.fast q V.tr
  refine Summable.of_norm_bounded_eventually
    (small_exp_sum u (half_pos p) (√(108*pref d))) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(grows u).eventually (any_energy V q v p w)] with n b
  rw [Real.norm_eq_abs]
  exact (b 0 q).2

#print axioms any_energy
#print axioms small_exp_sum
#print axioms UniformGround

end YMCS.Five.Exterior.Slab.AlongTime
