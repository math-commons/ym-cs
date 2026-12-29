import RankPressure
/-! Ground-weight slopes on an interval reaching from L to order L². The residual is nonnegative in the bulk normalization. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {S : Spectrum F} {T : ℝ}

def far (T : ℝ) (n : ℕ) := 2^(n+1)*side T n
def region (T : ℝ) (n : ℕ) := Set.Icc (side T n) (far T n)

lemma far_eq (T : ℝ) (n : ℕ) : far T n = side T (n+1+n) := by
  rw [far,side,side,pow_add (2:ℝ) (n+1) n,mul_assoc]

lemma far_pos (hT : 0 < T) (n : ℕ) : 0 < far T n := by
  rw [far_eq]
  exact side_pos hT _

lemma in_pos (hT : 0 < T) (a : x ∈ region T n) : 0 < x := (side_pos hT n).trans_le a.1

lemma near_far (hT : 0 < T) (n : ℕ) : side T (n+1) ≤ far T n := by
  rw [side_succ,far]
  exact mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n+1 by omega))
    (side_pos hT n).le

lemma far_in (hT : 0 < T) (n : ℕ) : far T n ∈ region T n := by
  have u := near_far hT n
  rw [side_succ] at u
  exact ⟨by linarith [side_pos hT n],le_rfl⟩

lemma near_in (hT : 0 < T) (n : ℕ) : side T n ∈ region T n :=
  ⟨le_rfl,(far_in hT n).1⟩

lemma region_scale (r : ℕ) (hT : 0 < T) (a : x ∈ region T n) :
    ∃ u ∈ reachSet r n, x = u*side T n := by
  have d := side_pos hT n
  refine ⟨x/side T n,⟨(one_le_div d).mpr a.1,(div_le_iff₀ d).mpr (a.2.trans ?_)⟩,
    (div_mul_cancel₀ x d.ne').symm⟩
  rw [far,pow_succ',← mul_assoc (2:ℝ) ((2:ℝ)^n) (degree r)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (degree_one _)) d.le

lemma excess_turn (a : Trace F) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    excess F z t x y = excess F z y t x := by
  rw [excess,excess,a.turn ht hx hy,show t*x*y = y*t*x by ring]

lemma side_top (hT : 0 < T) : Tendsto (side T) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hT

theorem Bulk.nonneg (w : Bulk F r T z) (h : Trace F) (hT : 0 < T)
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) : 0 ≤ excess F z t x y := by
  obtain ⟨n,a,b,c⟩ := ((side_top hT).eventually (eventually_ge_atTop t) |>.and
    (((side_top hT).eventually (eventually_ge_atTop x)).and
      ((side_top hT).eventually (eventually_ge_atTop y)))).exists
  have d := side_pos hT n
  have u : z ≤ dens F (side T n) (side T n) (side T n) :=
    (le_div_iff₀ (by positivity)).mpr (sub_nonneg.mp (w n).1)
  exact sub_nonneg.mpr ((le_div_iff₀ (by positivity : 0 < t*x*y)).mp
    (u.trans (dens_anti h ht hx hy a b c)))

def slopeAt (S : Spectrum F) (z x y : ℝ) := log (S.L x y 0) - z*(x*y)

lemma slope_lower (S : Spectrum F) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    t*slopeAt S z x y ≤ excess F z t x y := by
  unfold slopeAt excess
  linarith only [log_mass_nn (S.heat x y hx hy) ht]

lemma Expanding.slope_upper (h : Expanding S r T) (hT : 0 < T)
    (a : t ∈ region T n) (b : x ∈ region T n) (c : y ∈ region T n) (z : ℝ) :
    excess F z t x y ≤ t*slopeAt S z x y + log (degree r) := by
  obtain ⟨i,hx,rfl⟩ := region_scale r hT b
  obtain ⟨j,hy,rfl⟩ := region_scale r hT c
  have l := side_pos hT n
  have u := S.heat _ _ (in_pos hT b) (in_pos hT c)
  have m := Real.log_le_log (one_pos.trans_le (mass_one (thermal_list u l)))
    (h.bounds hT hx hy).1
  rw [log_mass u l] at m
  have p := log_mass_anti u l a.1
  unfold slopeAt excess
  linarith only [m,p]

end LimitRank

end Exterior
end YMCS.Five
end
