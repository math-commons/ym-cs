import OctaveCounts

/-!
# Two readings give near linearity across a fixed time interval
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

def CountLimit (F : Box) (d : ℕ) (R : ℝ) (X : ℕ → ℝ) :=
  Tendsto (fun n => Band.cost F d (X n) (scale R n) (scale R n)) atTop (𝓝 0)

structure Pins (F : Box) (d : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  rank : 0 < d
  short : CountLimit F d R (fun n => scale R n/4)
  half : CountLimit F d R (fun n => scale R n/2)

lemma Pins.full (u : Pins F d R) (a : Trace F) :
    CountLimit F d R (scale R) := by
  have j := scale_pos u.pos
  have v : CountLimit F d R (fun n => 2*(scale R n/4)) := by
    simp only [show ∀ r : ℝ, 2*(r/4) = r/2 by intro r; ring]
    exact u.half
  have w := continue_count a u.rank (fun n => div_pos (j n) (by norm_num : (0:ℝ)<4)) j
    u.short v
  simp only [show ∀ r : ℝ, 2*(2*(r/4)) = r by intro r;ring] at w
  exact w

lemma Pins.long (u : Pins F d R) (a : Trace F) :
    CountLimit F d R (fun n => 2*scale R n) := by
  have j := scale_pos u.pos
  have v : CountLimit F d R (fun n => 2*(scale R n/2)) := by
    simp only [show ∀ r : ℝ, 2*(r/2) = r by intro r;ring]
    exact u.full a
  have w := continue_count a u.rank (fun n => div_pos (j n) two_pos) j u.half v
  simp only [show ∀ r : ℝ, 2*(r/2) = r by intro r;ring] at w
  exact w

lemma CountLimit.small (v : CountLimit F d R X) (p : 0 < e) :
    ∀ᶠ n in atTop, |Band.cost F d (X n) (scale R n) (scale R n)| ≤ e := by
  have w := (show Tendsto _ atTop (𝓝 (0:ℝ)) from v).abs
  rw [abs_zero] at w
  exact (w.eventually (gt_mem_nhds p)).mono (fun _ h => h.le)

theorem Pins.straight (u : Pins F d R) (a : Trace F) (p : 0 < e) :
    ∀ᶠ n in atTop, Straight F d (scale R n) e := by
  have s : 0 < e/12 := by positivity
  filter_upwards [u.short.small s,u.half.small s,(u.full a).small s,(u.long a).small s]
    with n i j k l
  have b := end_short u.rank i j
  have c := end_long u.rank k l
  rw [show e = 4*(e/4) by ring]
  exact SquareSequence.straight a (scale_pos u.pos n) (by positivity)
    (by linarith only [b,p]) (by linarith only [c])

#print axioms Pins.full
#print axioms Pins.long
#print axioms CountLimit.small
#print axioms Pins.straight

end YMCS.Five.Exterior.Slab.SquareSequence
