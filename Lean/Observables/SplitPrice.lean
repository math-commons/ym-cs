import SplitWeights

/-!
# Controlling the price and the growth without a repeated spectrum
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

lemma change_nn (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y) :
    0 ≤ Reading.change F t x y := by
  have w := (a.convex i j).2 (show t ∈ Set.Ioi (0:ℝ) from h)
    (show 3*t ∈ Set.Ioi (0:ℝ) from (by positivity : 0 < 3*t))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at w
  rw [show 1/2*t+1/2*(3*t)=2*t by ring] at w
  exact sub_nonneg.mpr (one_le_exp_iff.mpr (by linarith only [w]))

theorem sixth_price (a : Trace F) (p : 2 ≤ d) (h : 0 < t) (i : 0 < x) (j : 0 < y)
    (w : cost F d t x y ≤ 5*e) (v : -(5/2)*e ≤ cost F d (2*t) x y)
    (s : e ≤ 1/1024) (r : 0 ≤ e) :
    |Reading.change F (2*t) x y| ≤ 9*e := by
  rw [abs_of_nonneg (change_nn a (by positivity) i j)]
  obtain ⟨_,m⟩ := a.lists i j
  obtain ⟨W,f,k⟩ := normalized_six m h (show 0 < d by omega)
  have b := excess_le p w (by linarith only [s]) (by positivity)
  have c := fourth_upper p s r v
  have q := f.sixth k (e:=e) (by unfold gapLog;linarith only [b,sq_nonneg e]) c s
  exact sixth_ratio p q.1 q.2 s r (price_identity (by omega : 0 < d) _ _)

lemma small_pad (p : 2 ≤ d) (w : cost F d (2*t) x y ≤ 5*e)
    (s : e ≤ 1/1024) : Reading.ratio F (2*t) x y < 129*d/128 := by
  let b := 2*F (2*t) x y - F (2*(2*t)) x y - log d
  have g : (2:ℝ) ≤ d := by exact_mod_cast p
  have o : (0:ℝ) < d := by linarith
  have j : b ≤ 1/256 := by
    apply le_of_mul_le_mul_right _ o
    change b*d ≤ _ at w
    linarith only [w,s,g]
  have l : exp b < 129/128 := by
    apply lt_of_mul_lt_mul_right _ (exp_pos (-b)).le
    rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [add_one_le_exp (-b),j]
  rw [Reading.ratio,show 2*F (2*t) x y - F (2*(2*t)) x y = b+log d by unfold b;ring,
    exp_add,exp_log o]
  linarith only [mul_lt_mul_of_pos_right l o]

#print axioms change_nn
#print axioms sixth_price
#print axioms small_pad

end YMCS.Five.Exterior.Slab.Band
