import SquareCooling

/-!
# Doubling the transverse periods from one square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y R S g z t ε : ℝ} {k : ℤ} {P : Period → ℝ}

lemma stretch_step {v w : ℝ} (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y)
    (p : F t v w ≤ 2*F t x y) (q : F (2*t) v w = F (2*(2*t)) x y) :
    loss F t v w ≤ stretch (loss F t x y) := by
  refine le_trans ?_ (stretched a h i j)
  rw [loss,miss,q]
  apply sub_le_sub_left
  exact exp_le_exp.mpr (by linarith only [p])

lemma widen_once (a : Trace F) (h : 0 < t) :
    loss F t (2*t) (2*(2*t)) ≤ stretch (loss F t (2*t) (2*t)) := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  apply stretch_step a h i i _ (a.turn i i j)
  have p := sub_nonpos.mp (exp_le_one_iff.mp (cool_log a i h i))
  rwa [a.turn h i j,a.turn h i i]

lemma widen_twice (a : Trace F) (h : 0 < t) :
    loss F t (2*(2*t)) (2*(2*t)) ≤ stretch (loss F t (2*t) (2*(2*t))) := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  apply stretch_step a h i j _ (a.turn i j j)
  have p := sub_nonpos.mp (exp_le_one_iff.mp (cool_log a i j h))
  rwa [a.turn j j h,a.turn i j h] at p

def defect (F : Box) (t : ℝ) := loss F t (2*t) (2*t)

lemma widen_square (a : Trace F) (h : 0 < t) :
    defect F t ≤ 1/2 → loss F t (2*(2*t)) (2*(2*t)) ≤ stretch (stretch (defect F t)) := by
  intro d
  refine (widen_twice a h).trans (stretch_mono (widen_once a h) ?_)
  exact (stretch_mono d (by norm_num)).trans (by norm_num [stretch])

#print axioms stretch_step
#print axioms widen_once
#print axioms widen_twice
#print axioms widen_square

end YMCS.Five.Exterior.Slab
