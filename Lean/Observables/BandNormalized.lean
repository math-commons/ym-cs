import BandQuarticTail

/-!
# Normalize the second moment to d before comparing the first and fourth
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}

lemma normalize (h : HeatList f X) (a : 0 < t) (p : 0 < d) :
    ∃ W, Quartic W d (2*d*(exp (gapLog d f t/2)-1))
      (d*exp (-gapLog d f (2*t))) := by
  let c := (log d - f (2*t))/2
  let W := fun i => exp c * X i^t
  have o : (0:ℝ) < d := by exact_mod_cast p
  have s (n : ℕ) (k : 0 < n) :
      HasSum (fun i => W i^n) (exp (f (n*t) + n*c)) := by
    have j : 0 < (n:ℝ) := by exact_mod_cast k
    have w := (h.2.2 _ (mul_pos j a)).mul_left (exp c^n)
    rw [add_comm,exp_add,exp_nat_mul]
    simp only [W,mul_pow]
    have v (i : ℕ) : X i ^ ((n:ℝ)*t) = (X i^t)^n := by
      rw [mul_comm,Real.rpow_mul (h.1 _),rpow_natCast]
    simp_rw [v] at w
    exact w
  refine ⟨W,fun i => mul_nonneg (exp_pos _).le (rpow_nonneg (h.1 _) _),
    fun i j v => mul_le_mul_of_nonneg_left
      (rpow_le_rpow (h.1 _) (h.2.1 v) a.le) (exp_pos _).le,?_,?_,?_⟩
  · have j := s 1 (by decide)
    simp only [pow_one,Nat.cast_one,one_mul] at j
    rw [show f t + c = log d + gapLog d f t/2 by unfold c gapLog;ring,
        exp_add,exp_log o] at j
    convert j using 1; ring
  · have j := s 2 (by decide)
    rw [Nat.cast_ofNat,show f (2*t) + 2*c = log d by unfold c; ring,exp_log o] at j
    exact j
  have j := s 4 (by decide)
  rw [Nat.cast_ofNat,show f (4*t) + 4*c = log d + -gapLog d f (2*t) by
    unfold c gapLog;rw [show 4*t=2*(2*t) by ring]; ring,exp_add,exp_log o] at j
  exact j

lemma excess_le (p : 2 ≤ d) (h : x * d ≤ e) (w : e ≤ 5/18) (q : 0 ≤ e) :
    2*d*(exp (x/2)-1) ≤ 2*(3*e/5) - (3*e/5)^2 := by
  have v : (2:ℝ) ≤ d := by exact_mod_cast p
  have j : x/2 ≤ 5/72 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by linarith)
    linarith only [h,w,v]
  have i : exp (x/2)*(1-x/2) ≤ 1 := by
    have k := mul_le_mul_of_nonneg_left (add_one_le_exp (-(x/2))) (exp_pos (x/2)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at k
    linarith only [k]
  have b : exp (x/2)-1 ≤ x/2/(1-x/2) := by
    rw [le_div_iff₀ (by linarith only [j])]
    linarith only [i]
  refine (mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2*d by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by linarith only [j])]
  have a : 11/10 * e ≤ 2*(3*e/5) - (3*e/5)^2 := by
    linarith only [mul_le_mul_of_nonneg_left w q]
  have k := mul_le_mul a (show 67/72 ≤ 1-x/2 by linarith only [j])
    (by norm_num) (by linarith only [a,q])
  linarith only [h,k,q]

#print axioms normalize
#print axioms excess_le

end YMCS.Five.Exterior.Slab.Band
