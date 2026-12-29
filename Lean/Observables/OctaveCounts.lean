import OctaveSqueeze

/-!
# Recovering all needed time lengths from two adjacent counts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}

lemma unscale (p : 0 < d) (u : |Band.cost F d t x y| ≤ e) :
    |2*F t x y-F (2*t) x y-log d| ≤ e := by
  rw [Band.cost,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)] at u
  exact (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast p : (1:ℝ) ≤ d)).trans u

lemma end_short (p : 0 < d) (i : |Band.cost F d (t/4) t t| ≤ e)
    (j : |Band.cost F d (t/2) t t| ≤ e) : residual F d t (1/4) ≤ 3/4*e := by
  have u := (abs_le.mp (unscale p i)).2
  have v := (abs_le.mp (unscale p j)).2
  rw [show 2*(t/4) = t/2 by ring] at u
  rw [show 2*(t/2) = t by ring] at v
  rw [residual,level,show 1/4*t = t/4 by ring]
  linarith only [u,v]

lemma end_long (p : 0 < d) (i : |Band.cost F d t t t| ≤ e)
    (j : |Band.cost F d (2*t) t t| ≤ e) : residual F d t 4 ≤ 3*e := by
  have u := (abs_le.mp (unscale p i)).1
  have v := (abs_le.mp (unscale p j)).1
  rw [show 2*(2*t) = 4*t by ring] at v
  rw [residual,level]
  linarith only [u,v]

lemma continue_count (a : Trace F) (p : 0 < d) (h : ∀ n, 0 < X n) (i : ∀ n, 0 < Y n)
    (u : Tendsto (fun n => Band.cost F d (X n) (Y n) (Y n)) atTop (𝓝 0))
    (v : Tendsto (fun n => Band.cost F d (2*X n) (Y n) (Y n)) atTop (𝓝 0)) :
    Tendsto (fun n => Band.cost F d (2*(2*X n)) (Y n) (Y n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (extra_zero p u v) v
    (fun n => extension a p (h n) (i n) (i n)) ?_
  intro n
  have j := h n
  exact count_anti a (by positivity) (i n) (i n) (by linarith only [j]) d

#print axioms unscale
#print axioms end_short
#print axioms end_long
#print axioms continue_count

end YMCS.Five.Exterior.Slab.SquareSequence
