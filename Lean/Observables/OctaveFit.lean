import OctaveCube

/-!
# Fitting the five-box Jensen deficit without rectangular spatial tests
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

lemma fit (a : Trace (Stress.rect P)) (h : 0 < t) (p : 0 ≤ e)
    (x : Straight (Stress.rect P) d t e) (z : Straight (Stress.rect P) d (4*t) e)
    (i : |doubleError (Stress.rect P) d t| ≤ e)
    (j : |doubleError (Stress.rect P) d (2*t)| ≤ e) :
    delta (box P t) ≤ 2*e ∧ |logB (box P t) - log d| ≤ e := by
  have b := cubic_third a h
  have k := (abs_le.mp (x 4 (by norm_num) (by norm_num))).2
  have m := (abs_le.mp (z (1/4) (by norm_num) (by norm_num))).2
  have g := abs_le.mp (x 3 (by norm_num) (by norm_num))
  have l := (abs_le.mp i).1
  have v := (abs_le.mp j).2
  unfold residual at k m g
  unfold doubleError at l v
  rw [show 2*(2*t) = 4*t by ring] at v
  rw [show 1/4*(4*t) = t by ring] at m
  have w : 0 < 4*t := by positivity
  have r : 0 < 3*t := by positivity
  rw [← a.turn h h w] at k
  rw [← a.turn h h r] at g
  unfold level Stress.rect at k m g l v
  unfold Stress.rect at b
  simp only [delta,logB,box,one_mul,abs_le]
  exact ⟨by linarith only [b,k,m,l,v,p], by linarith only [g,p],by linarith only [g,p]⟩

theorem Pins.fit (u : Pins (Stress.rect P) d R) (a : Trace (Stress.rect P)) (p : 0 < e) :
    ∀ᶠ n in atTop, delta (box P (scale R n)) < e ∧
      |logB (box P (scale R n))-log d| < e := by
  have o : 0 < e/3 := by positivity
  have z := u.straight a o
  have c := (u.cubes a).abs
  rw [abs_zero] at c
  have v := c.eventually (gt_mem_nhds o)
  filter_upwards [z,(tendsto_add_atTop_nat 4).eventually z,
    v,(tendsto_add_atTop_nat 2).eventually v] with n x y i j
  change Straight _ _ (scale R (n+4)) _ at y
  change |doubleError _ _ (scale R (n+2))| < _ at j
  rw [double_step] at j
  rw [show n+4=n+2+2 by omega,double_step,double_step,
    show 2*(2*scale R n) = 4*scale R n by ring] at y
  have b := SquareSequence.fit a (scale_pos u.pos n) o.le x y i.le j.le
  exact ⟨by linarith only [b.1,p],by linarith only [b.2,p]⟩

#print axioms fit
#print axioms Pins.fit

end YMCS.Five.Exterior.Slab.SquareSequence
