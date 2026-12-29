import RankUniform
/-! Integer rounding from three traces without any ratio of nearby partition functions. We retain the exact threshold set. -/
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

variable {W : ℕ → ℝ} {A B D : ℝ} {m : ℕ}

structure Three (W : ℕ → ℝ) (A B D : ℝ) : Prop where
  nn : ∀ i, 0 ≤ W i
  order : Antitone W
  first : HasSum W A
  second : HasSum (fun i => (W i)^2) B
  third : HasSum (fun i => (W i)^3) D

lemma Three.defect (m : Three W A B D) :
    HasSum (fun i => W i*(W i-1)^2) (D-2*B+A) := by
  rw [show (fun i => W i*(W i-1)^2) = (fun i => (W i)^3-2*(W i)^2+W i) by
    funext i; ring]
  exact (m.third.sub (m.second.mul_left 2)).add m.first

theorem Three.count (m : Three W A B D) :
    ∃ d : ℕ, (∀ i, i < d ↔ 1/3 ≤ W i) ∧ |(d:ℝ) - (2*A-B)| ≤ 4*(D-2*B+A) := by
  have l : ∃ i, W i < 1/3 :=
    (m.first.summable.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))).exists
  let d := Nat.find l
  have eq (i) : i < d ↔ 1/3 ≤ W i :=
    ⟨fun h => le_of_not_gt (Nat.find_min l h),fun h => lt_of_not_ge fun e =>
      (not_lt_of_ge h) (lt_of_le_of_lt (m.order e) (Nat.find_spec l))⟩
  have s : HasSum (fun i => threshold (W i)) (d:ℝ) := by
    have b : ∀ i ∉ range d, threshold (W i) = 0 := fun i h => by
      simp only [threshold,← eq, if_neg (mt mem_range.mpr h)]
    have c : HasSum (fun i => threshold (W i)) (∑ i ∈ range d, threshold (W i)) :=
      hasSum_sum_of_ne_finset_zero b
    have e : ∑ i ∈ range d, threshold (W i) = (d:ℝ) := by
      calc
        _ = ∑ _i ∈ range d, (1:ℝ) := sum_congr rfl fun i h => by
          exact if_pos ((eq i).mp (mem_range.mp h))
        _ = _ := by simp
    rwa [e] at c
  have u := s.sub ((m.first.mul_left 2).sub m.second)
  have v := m.defect.mul_left 4
  refine ⟨d,eq,abs_le.mpr ⟨?_,?_⟩⟩
  · exact hasSum_le (fun i => (abs_le.mp (rounding (m.nn i))).1) v.neg u
  exact hasSum_le (fun i => (abs_le.mp (rounding (m.nn i))).2) u v

def weights (S : Spectrum F) (z t x y : ℝ) (j : ℕ) :=
  S.L x y j ^ t / exp (z*(t*x*y))

def Z (F : Box) (z : ℝ) : Box := fun t x y => exp (excess F z t x y)

lemma weights_sum (S : Spectrum F) (z : ℝ) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (hm : 0 < m) :
    HasSum (fun i => weights S z t x y i ^ m) (Z F z (m*t) x y) := by
  have w := S.heat x y hx hy
  have d : (0:ℝ) < m := by exact_mod_cast hm
  have v := (w.2.2 _ (mul_pos d ht)).div_const (exp (z*(t*x*y)) ^ m)
  rw [Z,excess,exp_sub,show z*((m*t)*x*y) = (m:ℝ)*(z*(t*x*y)) by ring,exp_nat_mul]
  have e (i : ℕ) : S.L x y i ^ ((m:ℝ)*t) = (S.L x y i ^ t)^m := by
    rw [mul_comm,Real.rpow_mul (w.1 _),rpow_natCast]
  simpa only [weights,div_pow,e] using v

theorem three (S : Spectrum F) (z : ℝ) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    Three (weights S z t x y) (Z F z t x y) (Z F z (2*t) x y) (Z F z (3*t) x y) := by
  have w := S.heat x y hx hy
  refine ⟨fun i => div_nonneg (rpow_nonneg (w.1 _) _) (exp_pos _).le,fun i j e =>
    div_le_div_of_nonneg_right (rpow_le_rpow (w.1 _) (w.2.1 e) ht.le) (exp_pos _).le,?_,?_,?_⟩
  · simpa using weights_sum S z ht hx hy (by decide : 0 < 1)
  · simpa using weights_sum S z ht hx hy (by decide : 0 < 2)
  simpa using weights_sum S z ht hx hy (by decide : 0 < 3)

end LimitRank

end Exterior
end YMCS.Five
end
