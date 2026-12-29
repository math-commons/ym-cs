import JointTilt

/-!
# Controlling the next change of thermal count by the preceding change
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
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

lemma row_eighth (h : HeatList f X) (a : 0 < t) (l : ℕ) (b : Stress.effective f t ≤ l) :
    powerSum f t 8 ≤ Stress.effective f t +
      (3+factor l) * (powerSum f t 4 - Stress.effective f t) := by
  obtain ⟨v,r⟩ := row_base h a
  have nn (i : ℕ) : 0 ≤ row f X t i := mul_nonneg (exp_pos _).le (rpow_nonneg (h.1 _) _)
  have y (i : ℕ) : penalty (row f X t i^2) ≤ factor l * penalty (row f X t i) := by
    have m := v.summable.le_tsum i (fun j _ => nn j)
    rw [v.tsum_eq] at m
    exact penalty_double (nn i) (m.trans b)
  have w := row_sum h a (by decide : 0 < 4)
  have q := row_sum h a (by decide : 0 < 8)
  have u := (q.sub (w.mul_left 3)).add (r.mul_left 2)
  have p := ((w.sub (r.mul_left 3)).add (v.mul_left 2)).mul_left (factor l)
  have e : powerSum f t 8 - 3*powerSum f t 4 + 2*Stress.effective f t ≤
      factor l * (powerSum f t 4 - 3*Stress.effective f t + 2*Stress.effective f t) := by
    apply hasSum_le _ u p
    intro i
    have z := y i
    unfold penalty at z
    linarith only [z]
  linarith only [e]

lemma row_change (h : HeatList f X) (a : 0 < t) (l : ℕ) (b : Stress.effective f t ≤ l)
    (p : 0 ≤ drift f t) :
    drift f (2*t) ≤ (3+factor l) * (exp (drift f t)-1) := by
  have e := row_eighth h a l b
  rw [(row_exp f t).1,(row_exp f t).2] at e
  have w := mul_le_mul_of_nonneg_left (add_one_le_exp (3*drift f t+drift f (2*t)))
    (show 0 ≤ Stress.effective f t by unfold Stress.effective;positivity)
  apply le_of_mul_le_mul_left _ (show 0 < Stress.effective f t from exp_pos _)
  linarith only [e,w,mul_nonneg (show 0 ≤ Stress.effective f t from (exp_pos _).le) p]

#print axioms row_eighth
#print axioms row_change

end YMCS.Five.Exterior.Slab.Band
