import PairCubes

/-! Three rank-one slab estimates suffice by doubling one side at a time. -/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid Strip.Cutoff

variable {F : Box} {x y R S g M : ℝ} {k : ℤ} {P : Period → ℝ}
variable {f : ℝ → ℝ} {X α w : ℕ → ℝ}

def purity (F : Box) (x y : ℝ) := exp (F 2 x y - 2*F 1 x y)

lemma three_identity (h : Trace F) :
    doubleRatio F = purity F 1 1 ^ 4 * purity F 1 2 ^ 2 * purity F 2 2 := by
  have p : (0:ℝ) < 2 := by norm_num
  unfold doubleRatio purity
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,
    h.turn one_pos one_pos p,h.turn one_pos p p]
  push_cast
  congr 1
  ring

lemma purity_lower (a : HeatList f X) (z : Above X 1 M)
    (l : entropy f 1 + 2*log 5600 ≤ M) :
    (5599/5600:ℝ)^2 ≤ exp (f 2 - 2*f 1) := by
  have p := one_pos.trans_le (mass_one (thermal_list a one_pos))
  have v : fraction X 1 1 ≤ 1/5600 := by
    refine (fraction_bound a z one_pos).trans ((exp_le_exp.mpr
      (show (entropy f 1 - M*1)/2 ≤ -log 5600 by linarith only [l])).trans_eq ?_)
    rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 5600),one_div]
  rw [fraction,div_le_iff₀ p] at v
  have s := mass_split a 1 one_pos
  have u : 5599/5600 * mass (thermal X 1) ≤ 1 := by
    rw [Nat.cast_one] at s
    linarith only [v,s]
  rw [thermal_mass a one_pos,rpow_one,← mul_div_assoc,div_le_iff₀ a.top,one_mul] at u
  have j := log_mass_nn a (by norm_num : (0:ℝ) < 2)
  have e : X 0 ^ 2 ≤ exp (f 2) := by
    have b := exp_le_exp.mpr j
    rwa [two_mul,exp_add,exp_log a.top,← sq] at b
  rw [exp_sub,two_mul,exp_add,le_div_iff₀ (by positivity),← sq,← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) u 2).trans e

def ThreeTest (F : Box) (x y : ℝ) :=
  ∃ (X : ℕ → ℝ) (M : ℝ), HeatList (fun t => F t x y) X ∧ Above X 1 M ∧
    entropy (fun t => F t x y) 1 + 2*log 5600 ≤ M

lemma ThreeTest.lower (h : ThreeTest F x y) : (5599/5600:ℝ)^2 ≤ purity F x y := by
  obtain ⟨_,_,a,z,l⟩ := h
  exact purity_lower a z l

theorem three_ratio (h : Trace F) (a : ThreeTest F 1 1) (b : ThreeTest F 1 2)
    (c : ThreeTest F 2 2) : 399/400 ≤ doubleRatio F := by
  rw [three_identity h]
  have p : 0 ≤ (5599/5600:ℝ)^2 := sq_nonneg _
  refine le_trans ?_ (mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ p a.lower 4) (pow_le_pow_left₀ p b.lower 2)
      (by positivity) (by unfold purity; positivity)) c.lower p (by unfold purity; positivity))
  norm_num

def OnePanel (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (P : Period → ℝ) (R x y : ℝ) :=
  ∃ M : ℝ, entropy (fun t => box P R t x y) 1 + 2*log 5600 ≤ M ∧
    ∃ T : Tower α w g k R x y, ∃ᶠ i in atTop, BoundOnMatrix (T.panel i) (α i/R) 1 M

lemma OnePanel.test (a : Profile α w g k P) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (c : 0 < R) (h : Trace (box P R))
    (u : 0 < x) (v : 0 < y) (l : OnePanel α w g k P R x y) :
    ThreeTest (box P R) x y := by
  obtain ⟨M,d,T,t⟩ := l
  obtain ⟨Y,q⟩ := h.lists u v
  exact ⟨Y,M,q,panel_above a p e c u v T t q,d⟩

theorem three_panels (a : Profile α w g k P) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (c : 0 < R) (o : 0 < g) (kP : Candidate g k P)
    (u : OnePanel α w g k P R 1 1) (v : OnePanel α w g k P R 1 2)
    (l : OnePanel α w g k P R 2 2) (z : ℝ) :
    Result (box (slide P z) R) 1 ∧
      ∃ ν, 0 < ν ∧ Strip.Reconstructs (box (slide P z) R) ν := by
  have t := actual_trace o kP c 0
  rw [show slide P 0 = P by funext L; simp [slide]] at t
  have j : (0:ℝ) < 2 := by norm_num
  have b := three_ratio t (u.test a p e c t one_pos one_pos)
    (v.test a p e c t one_pos j) (l.test a p e c t j j)
  have d : 399/400 ≤ doubleRatio (box (slide P z) R) := by
    rw [shift_box,double_shift]
    exact b
  have f := double_result (actual_trace o kP c z) d
  exact ⟨f,Strip.plane_gap f⟩

#print axioms three_identity
#print axioms purity_lower
#print axioms ThreeTest.lower
#print axioms three_ratio
#print axioms OnePanel.test
#print axioms three_panels

end YMCS.Five.Exterior.Slab
