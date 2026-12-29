import OctavePins

/-!
# Convergence of the doubled-cube residual at a prescribed rank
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

theorem Pins.jumps (u : Pins F d R) (a : Trace F) :
    Tendsto (fun n => jump F d (scale R n)) atTop (𝓝 0) := by
  apply trap (fun n => jump_cap a (scale_pos u.pos n) d)
  intro e p
  have z := u.straight a p
  filter_upwards [z,(tendsto_add_atTop_nat 1).eventually z,(tendsto_add_atTop_nat 2).eventually z]
    with n i j k
  change Straight F d (scale R (n+1)) e at j
  change Straight F d (scale R (n+2)) e at k
  rw [step] at j ⊢
  rw [double_step] at k
  exact drift_bounds a (scale_pos u.pos n) p.le i j k

def doubleError (F : Box) (d : ℕ) (t : ℝ) := level F d (2*t)-8*level F d t

lemma pair_jump (F : Box) (d : ℕ) (t : ℝ) :
    doubleError F d t = 2*q*jump F d t + jump F d (q*t) := by
  unfold doubleError jump
  rw [←mul_assoc q q t,q_sq]
  linarith only [congrArg (fun u => u*level F d t) q_sq]

theorem Pins.cubes (u : Pins F d R) (a : Trace F) :
    Tendsto (fun n => doubleError F d (scale R n)) atTop (𝓝 0) := by
  have k := u.jumps a
  have v := (k.const_mul (2*q)).add (k.comp (tendsto_add_atTop_nat 1))
  rw [mul_zero,zero_add] at v
  exact v.congr fun n => by simp only [Function.comp_apply,step,pair_jump]

#print axioms Pins.jumps
#print axioms pair_jump
#print axioms Pins.cubes

end YMCS.Five.Exterior.Slab.SquareSequence
