import ReadCompare

/-!
# A common numerical budget for paired time readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Reading
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
variable {J : ℝ}

def ratio (F : Box) (t x y : ℝ) := exp (2*F t x y - F (2*t) x y)

def change (F : Box) (t x y : ℝ) :=
  exp (F t x y + F (3*t) x y - 2*F (2*t) x y) - 1

lemma between (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y) :
    |change F t x y| ≤ ratio F t x y - 1 := by
  have w := (a.convex i j).2 (show t ∈ Set.Ioi (0:ℝ) from h)
    (show 3*t ∈ Set.Ioi (0:ℝ) from (by positivity : 0 < 3*t))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at w
  rw [show 1/2*t+1/2*(3*t)=2*t by ring] at w
  have k := (a.lists i j).choose_spec
  have u := log_mass_anti k (by positivity : 0 < 2*t) (by linarith : 2*t ≤ 3*t)
  have m := log_mass_nn k h
  unfold change ratio
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (by linarith only [w])))]
  rw [sub_le_sub_iff_right,exp_le_exp]
  linarith only [u,m]
lemma after_double {b : ℝ} (p : 0 ≤ b) (q : b ≤ ε) (s : ε ≤ 1/16)
    (w : 2*e*(1-b)^2 ≤ b^2) :
    e ≤ 3/5*ε^2 := by
  by_cases j : e ≤ 0
  · exact j.trans (by positivity)
  have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16)
    (show 15/16 ≤ 1-b by linarith only [q,s]) 2
  have y := mul_le_mul_of_nonneg_left v (show 0 ≤ 2*e by linarith only [j])
  linarith only [w,y,pow_le_pow_left₀ p q 2,sq_nonneg ε]

theorem ratio_cost (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y)
    (w : loss F t x y ≤ ε) (s : ε ≤ 1/16) :
    ratio F (2*t) x y - 1 ≤ (4/5*ε)^2 := by
  have p := nonneg a h i j
  have v := after_double p w s (sharp_loss a h i j)
  have z : ε^2 ≤ 1/256 := by
    linarith only [pow_le_pow_left₀ (p.trans w) s 2]
  have b : 15/16 ≤ 1-loss F (2*t) x y := by linarith only [v,z]
  have c : ratio F (2*t) x y * (1-loss F (2*t) x y) = 1 := by
    rw [ratio,loss,miss,sub_sub_cancel,← exp_add,sub_add_sub_cancel,sub_self,exp_zero]
  apply le_of_mul_le_mul_right _ (show 0 < 1-loss F (2*t) x y by linarith only [b])
  rw [sub_mul,c,one_mul]
  linarith only [v,mul_le_mul_of_nonneg_left b (sq_nonneg ε)]

#print axioms between
#print axioms after_double
#print axioms ratio_cost

end YMCS.Five.Exterior.Slab.Reading
