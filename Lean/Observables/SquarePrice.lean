import SquareBulk

/-!
# An explicit bulk coefficient and exponential trace bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}

theorem CubeDecay.excess_bound (h : CubeDecay F μ) (a : Trace F) (p : 0 < μ) (K : ℝ) :
    ∀ᶠ L in atTop, ∀ t ∈ Set.Icc L (K*L), ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L),
      excess F (floorPrice F) t x y ∈ Set.Icc 0 (2*exp (-μ*L)) := by
  obtain ⟨N,m⟩ := eventually_atTop.1 (h K)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with L w q
  intro t ht x hx y hy
  have b := q.trans_le ht.1
  have c := q.trans_le hx.1
  have d := q.trans_le hy.1
  have u : margin F (exp (-μ*L)) t x y ∈ lowerBounds (prices F) := by
    refine margin_lower a b c d (exp_pos _).le fun n => ?_
    have r := le_mul_of_one_le_left q.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n))
    have i {z} (v : z ∈ Set.Icc L (K*L)) : 2^n*z ∈ Set.Icc (2^n*L) (K*(2^n*L)) :=
      ⟨mul_le_mul_of_nonneg_left v.1 (by positivity),
        (mul_le_mul_of_nonneg_left v.2 (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq (by ring)⟩
    exact (m _ (w.trans r) _ (i ht) _ (i hx) _ (i hy)).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left r (neg_nonpos.mpr p.le))) (by norm_num))
  have f : margin F (exp (-μ*L)) t x y ≤ floorPrice F := le_csInf (prices_live F) u
  have e : floorPrice F ≤ dens F t x y := csInf_le ⟨_,u⟩ ⟨t,x,y,b,c,d,rfl⟩
  have v : 0 < t*x*y := by positivity
  unfold margin at f
  unfold LimitRank.dens at e
  unfold LimitRank.excess
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ v).mp e),by linarith only [(div_le_iff₀ v).mp f]⟩

theorem CubeDecay.fast (h : CubeDecay F μ) (a : Trace F) (p : 0 < μ) :
    Fast F (floorPrice F) 1 (pref 1) μ := by
  intro K
  have u : Tendsto (fun L : ℝ => exp (-μ*L)) atTop (𝓝 0) := by
    simp_rw [neg_mul]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop p))
  filter_upwards [h.excess_bound a p K,u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
    with L q v
  intro t ht x hx y hy
  obtain ⟨i,j⟩ := q t ht x hx y hy
  have e := exp_estimate i (by linarith only [j,v])
  rw [CloseAt,LimitRank.Z,Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr i))]
  rw [show pref 1 = 16 by norm_num [pref,degree]]
  linarith only [e,j,exp_pos (-μ*L)]

theorem SquareAt.fast (a : Trace F) (v : SquareAt F R α) (p : 0 < μ) (k : μ < α) :
    Fast F (floorPrice F) 1 (pref 1) μ :=
  ((v.axis a p k).cubes a).fast a p

#print axioms CubeDecay.excess_bound
#print axioms CubeDecay.fast
#print axioms SquareAt.fast

end YMCS.Five.Exterior.Slab
