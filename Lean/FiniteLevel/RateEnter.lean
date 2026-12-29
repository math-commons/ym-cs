import RateFinish
/-!
# Start at the original order-two reading and move to any intermediate order
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
lemma tilt (h : Trace F) (p : 0 < t) (i : 1 < a) (j : a < 2) (m : Valid v)
    (d : Wins F t 2 v) : Wins F (t * (2/a)) a (v^(2/a)) := by
  have q : 0 < t*2 := by positivity
  have b := one_pos.trans i
  have e : 1 < 2/a := (lt_div_iff₀ b).mpr (by linarith)
  have z : 2/a ≤ 2 := (div_le_iff₀ b).mpr (by linarith)
  unfold Wins Meets
  rw [mul_assoc,div_mul_cancel₀ _ b.ne']
  exact cool (h.lists q q).choose_spec p m e z i
    (div_mul_cancel₀ (2:ℝ) b.ne').ge d

theorem Pace.start (w : Pace a s q E K) (j : a < 2) (h : Trace F) (p : 0 < t)
    (b : 0 < α) (z : 0 < v) (k : K*a/2 + α*t < -log v)
    (u : Room a q E v) (d : Wins F t 2 v) : ∃ T, SquareAt F T α := by
  have i := w.dilate.trans_le w.fits
  have r := one_pos.trans i
  have e : 1 < 2/a := (lt_div_iff₀ r).mpr (by linarith)
  have m := (u.edges i w.dilate.le w.ratio w.price).1
  have l : v^(2/a) ≤ v :=
    (Real.rpow_le_rpow_of_exponent_ge z m.2.le e.le).trans_eq (rpow_one _)
  refine w.at_rate j.le h (by positivity) b (rpow_pos_of_pos z _) ?_
    (u.down i (rpow_pos_of_pos z _).le l) (tilt h p i j m d)
  rw [Real.log_rpow z]
  field_simp
  linarith only [k]

#print axioms tilt
#print axioms Pace.start
end YMCS.Marked.FiniteLevel.Rectangle.Quant
