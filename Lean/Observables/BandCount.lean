import BandCooling

/-!
# The rescaled logarithm of the effective thermal count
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

def cost (F : Box) (d : ℕ) (t x y : ℝ) :=
  (2*F t x y - F (2*t) x y - log d) * d

lemma count_anti (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y) (b : t ≤ s) (d : ℕ) :
    cost F d s x y ≤ cost F d t x y := by
  have q := longer a h i j b
  rw [loss,loss,miss,miss,sub_le_sub_iff_left,exp_le_exp] at q
  exact mul_le_mul_of_nonneg_right (by linarith only [q] :
    2*F s x y - F (2*s) x y - log d ≤ 2*F t x y - F (2*t) x y - log d)
    (Nat.cast_nonneg _)

lemma moment_second (p : 0 < d) (f : ℝ → ℝ) (t : ℝ) :
    moment d f t 2 = d*exp (-gapLog d f t) := by
  rw [moment,gapLog,show f (↑(2:ℕ)*t) + ↑(2:ℕ)*(log d - f t) =
      log d + -(2*f t - f (2*t) - log d) by push_cast;ring,exp_add,
    exp_log (by exact_mod_cast p : 0 < (d:ℝ))]

lemma moment_ratio (p : 0 < d) (f : ℝ → ℝ) (t : ℝ) :
    moment d f t 2 ^ 2 = d*moment d f t 4*exp (gapLog d f (2*t)) := by
  have o : (d:ℝ) = exp (log d) := (exp_log (by exact_mod_cast p : 0 < (d:ℝ))).symm
  rw [sq,moment,moment,gapLog,← exp_add]
  conv_rhs => lhs;lhs;rw [o]
  rw [← exp_add,← exp_add]
  push_cast
  congr 1
  ring_nf

theorem count_cool (a : Trace F) (p : 0 < d) (h : 0 < t) (i : 0 < x) (j : 0 < y)
    (k : cost F d t x y ≤ e) (s : e ≤ 1/8) :
    cost F d (2*t) x y ≤ 32*e^2 := by
  by_cases z : cost F d (2*t) x y ≤ 0
  · exact z.trans (by positivity)
  let f := fun u => F u x y
  obtain ⟨X,b⟩ := a.lists i j
  have u := (lt_of_not_ge z).le.trans (count_anti a h i j (by linarith : t ≤ 2*t) d)
  have q : 0 ≤ gapLog d f t := nonneg_of_mul_nonneg_left u (by exact_mod_cast p : 0 < (d:ℝ))
  change gapLog d f t*d ≤ e at k
  have l : (d:ℝ) - moment d f t 2 ≤ e := by
    rw [moment_second p]
    linarith only [k,mul_le_mul_of_nonneg_left (add_one_le_exp (-gapLog d f t))
      (Nat.cast_nonneg (α:=ℝ) d)]
  have m : moment d f t 2 ≤ d := by
    rw [moment_second p]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith only [q]))
  exact cooling_real (moments_three b h p) (sums b h d (by decide : 0 < 4)) p l s m
    (exp_pos _) (moment_ratio p f t) (exp_pos _)

#print axioms count_anti
#print axioms moment_second
#print axioms moment_ratio
#print axioms count_cool

end YMCS.Five.Exterior.Slab.Band
