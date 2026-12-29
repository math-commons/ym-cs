import SquareWindow

/-!
# Covering every sufficiently large real period at any smaller rate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}

lemma SquareAt.cover (a : Trace F) (v : SquareAt F R α) (k : μ < α)
    (K : ℝ) : ∀ᶠ L in atTop, ∃ s, 0 < s ∧ s ≤ L ∧
      control F s (K*L) (budget μ s) := by
  obtain ⟨j,J⟩ := pow_unbounded_of_one_lt K (by norm_num : (1:ℝ)<2)
  have h := v.length
  have p : 0 < 2*R := by positivity
  filter_upwards [eventually_ge_atTop (2*R),
    eventually_ge_atTop (2 * ((1620*9^j)/(α-μ)))] with L l w
  obtain ⟨n,b,e⟩ := exists_nat_pow_near ((one_le_div p).mpr l) (by norm_num : (1:ℝ)<2)
  let s := 2*(2^n*R)
  have q : 0 < s := by unfold s;positivity
  have i : s ≤ L := by
    dsimp only [s]
    linarith only [(le_div_iff₀ p).mp b]
  have u : L ≤ 2*s := by
    rw [pow_succ] at e
    dsimp only [s]
    linarith only [(div_lt_iff₀ p).mp e]
  have r := (v.many a n).window a
  have g := expand_square a q le_rfl (by positivity) r j
  have d : K*L ≤ 2^j*(2*s) := (mul_le_mul_of_nonneg_right J.le (p.le.trans l)).trans
    (mul_le_mul_of_nonneg_left u (by positivity))
  refine ⟨s,q,i,fun x hx y hy => (g x ⟨hx.1,hx.2.trans d⟩ y ⟨hy.1,hy.2.trans d⟩).trans ?_⟩
  have t : 1620*9^j ≤ exp ((α-μ)*s) := by
    have f : 1620*9^j / (α-μ) ≤ s := by linarith only [u,w]
    linarith only [(div_le_iff₀ (sub_pos.mpr k)).mp f,add_one_le_exp ((α-μ)*s)]
  have m := mul_le_mul_of_nonneg_right t (exp_pos (-α*s)).le
  rw [← exp_add,show (α-μ)*s + -α*s = -μ*s by ring] at m
  change 9^j * (5 * exp (-α*s)) ≤ exp (-μ*s)/324
  linarith only [m]

theorem SquareAt.windows (a : Trace F) (v : SquareAt F R α) (p : 0 < μ) (k : μ < α)
    (K : ℝ) : ∀ᶠ L in atTop, ∃ s, 0 < s ∧ s ≤ L ∧
      ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L), Exterior.window F x y s μ := by
  filter_upwards [v.cover a k K] with L w
  obtain ⟨s,h,i,b⟩ := w
  refine ⟨s,h,i,fun x hx y hy => window_of_budget h p.le ?_⟩
  exact b _ ⟨i.trans hx.1,hx.2⟩ _ ⟨i.trans hy.1,hy.2⟩

#print axioms SquareAt.cover
#print axioms SquareAt.windows

end YMCS.Five.Exterior.Slab
