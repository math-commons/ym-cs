import BandFourth

/-!
# A one-sided estimate on cooling a split low band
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

lemma cooling_real (v : Three W d B C) (q : HasSum (fun i => W i ^ 4) D)
    (p : 0 < d) (k : d - B ≤ e) (s : e ≤ 1/8) (u : B ≤ d) (l : 0 < B)
    (f : B^2 = d*D*exp x) (m : 0 < D) : x*d ≤ 32 * e^2 := by
  have i : (1:ℝ) ≤ d := by exact_mod_cast p
  by_cases j : x ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg j (Nat.cast_nonneg d)).trans (by positivity)
  have w := lt_of_not_ge j
  have b : D ≤ B := by
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
    have a := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr w.le)
      (show 0 ≤ (d:ℝ)*D by positivity)
    linarith only [a,f,mul_le_mul_of_nonneg_right u l.le]
  obtain ⟨h,r⟩ := fourth_ge v q k b s
  have y : (d:ℝ)/2 ≤ D := by
    linarith only [k,r,i,s,pow_le_pow_left₀ h s 2]
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp x)
    (show 0 ≤ (d:ℝ)*D by positivity)
  have z : B^2 ≤ d*(2*B-d) + e^2 := by
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr u) k 2]
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  linarith only [z,a,f,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_right i (sq_nonneg e),sq_nonneg e,
    mul_le_mul_of_nonneg_left y (show 0 ≤ x*(d:ℝ) by positivity)]

def gapLog (d : ℕ) (f : ℝ → ℝ) (t : ℝ) := 2*f t - f (2*t) - log d

def moment (d : ℕ) (f : ℝ → ℝ) (t : ℝ) (m : ℕ) :=
  exp (f (m*t) + m*(log d - f t))

def scaled (d : ℕ) (f : ℝ → ℝ) (X : ℕ → ℝ) (t : ℝ) (i : ℕ) :=
  exp (log d - f t)*X i^t

lemma sums (h : HeatList f X) (a : 0 < t) (d : ℕ) (b : 0 < n) :
    HasSum (fun i => scaled d f X t i ^ n) (moment d f t n) := by
  have j : 0 < (n:ℝ) := by exact_mod_cast b
  have w := (h.2.2 _ (mul_pos j a)).mul_left (exp (log d - f t)^n)
  rw [moment,add_comm,exp_add,exp_nat_mul]
  simp only [scaled,mul_pow]
  have v (i : ℕ) : X i ^ ((n:ℝ)*t) = (X i^t)^n := by
    rw [mul_comm,Real.rpow_mul (h.1 _),rpow_natCast]
  simp_rw [v] at w
  exact w

lemma moments_three (h : HeatList f X) (a : 0 < t) (p : 0 < d) :
    Three (scaled d f X t) d (moment d f t 2) (moment d f t 3) := by
  refine ⟨fun i => mul_nonneg (exp_pos _).le (rpow_nonneg (h.1 _) _),fun i j v =>
    mul_le_mul_of_nonneg_left (rpow_le_rpow (h.1 _) (h.2.1 v) a.le) (exp_pos _).le,?_,
    sums h a d (by decide),sums h a d (by decide)⟩
  have w := sums h a d (by decide : 0 < 1)
  simpa only [moment,Nat.cast_one,one_mul,pow_one,
    show f t+(log d - f t) = log d by ring,exp_log (by exact_mod_cast p : 0 < (d:ℝ))] using w

#print axioms cooling_real
#print axioms sums
#print axioms moments_three

end YMCS.Five.Exterior.Slab.Band
