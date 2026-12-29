import SplitSixth

/-!
# The price of a doubled interval in terms of three heat moments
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
variable {u J : ℝ}


lemma normalized_six (h : HeatList f X) (a : 0 < t) (p : 0 < d) :
    ∃ W, Quartic W d (2*d*(exp (gapLog d f t/2)-1))
      (d*exp (-gapLog d f (2*t))) ∧
      HasSum (fun i => W i^6) (exp (f (6*t)+6*((log d-f (2*t))/2))) := by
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
  refine ⟨W,⟨fun i => mul_nonneg (exp_pos _).le (rpow_nonneg (h.1 _) _),
    fun i j v => mul_le_mul_of_nonneg_left
      (rpow_le_rpow (h.1 _) (h.2.1 v) a.le) (exp_pos _).le,?_,?_,?_⟩,?_⟩
  · have j := s 1 (by decide)
    simp only [pow_one,Nat.cast_one,one_mul] at j
    rw [show f t + c = log d + gapLog d f t/2 by unfold c gapLog;ring,
        exp_add,exp_log o] at j
    convert j using 1; ring
  · have j := s 2 (by decide)
    rw [Nat.cast_ofNat,show f (2*t) + 2*c = log d by unfold c; ring,exp_log o] at j
    exact j
  · have j := s 4 (by decide)
    rw [Nat.cast_ofNat,show f (4*t) + 4*c = log d + -gapLog d f (2*t) by
      unfold c gapLog;rw [show 4*t=2*(2*t) by ring]; ring,exp_add,exp_log o] at j
    exact j
  simpa only [Nat.cast_ofNat] using s 6 (by decide)

lemma price_identity (p : 0 < d) (f : ℝ → ℝ) (t : ℝ) :
    (d*exp (-gapLog d f (2*t)))^2*
      (1+(exp (f (2*t)+f (3*(2*t))-2*f (2*(2*t))) - 1)) =
    d*exp (f (6*t)+6*((log d-f (2*t))/2)) := by
  have o : (d:ℝ) = exp (log d) := (exp_log (by exact_mod_cast p : 0 < (d:ℝ))).symm
  rw [gapLog,add_sub_cancel,show 3*(2*t)=6*t by ring]
  conv_rhs => lhs;rw [o]
  conv_lhs => lhs;lhs;lhs;rw [o]
  rw [sq,← exp_add,← exp_add,← exp_add,← exp_add]
  congr 1
  ring

lemma fourth_upper (p : 2 ≤ d) (s : e ≤ 1/1024) (r : 0 ≤ e)
    (h : -(5/2)*e ≤ x*d) : (d:ℝ)*exp (-x) ≤ d+3*e := by
  have j : (2:ℝ) ≤ d := by exact_mod_cast p
  have i : -(1/100) ≤ x := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by linarith)
    linarith only [j,s,h]
  apply le_of_mul_le_mul_right _ (show 0 < exp x from exp_pos _)
  rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one]
  linarith only [h,r,mul_le_mul_of_nonneg_left (add_one_le_exp x)
    (show 0 ≤ (d:ℝ)+3*e by positivity),mul_le_mul_of_nonneg_right i r]

#print axioms normalized_six
#print axioms price_identity
#print axioms fourth_upper

end YMCS.Five.Exterior.Slab.Band
