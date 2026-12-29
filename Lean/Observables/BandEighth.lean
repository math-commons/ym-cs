import BandRapid

/-!
# Continuing the effective count to a third inverse temperature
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

def factor (d : ℕ) : ℝ := d*((d:ℝ)+1)^2*((d:ℝ)^2+2)

lemma penalty_double (h : 0 ≤ x) (w : x ≤ d) : penalty (x^2) ≤ factor d * penalty x := by
  have l : x*(x+1)^2*(x^2+2) ≤ factor d := by
    unfold factor
    gcongr
  have y : x*(x+1)^2*(x^2+2) ≤ factor d * (x+2) :=
    l.trans (le_mul_of_one_le_right (by unfold factor; positivity) (by linarith only [h]))
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_right y (show 0 ≤ x*(x-1)^2 by positivity)]

def adjust (d : ℕ) (B D : ℝ) := 3*D-2*B + factor d * (D - 3*B + 2*d)

lemma eighth (v : Three W d B C) (w : HasSum (fun i => W i^4) D)
    (q : HasSum (fun i => W i^8) L) : L ≤ adjust d B D := by
  have y (i : ℕ) : penalty (W i^2) ≤ factor d * penalty (W i) := by
    have m := v.first.summable.le_tsum i (fun j _ => v.nn j)
    rw [v.first.tsum_eq] at m
    exact penalty_double (v.nn i) m
  have a := (q.sub (w.mul_left 3)).add (v.second.mul_left 2)
  have b := ((w.sub (v.second.mul_left 3)).add (v.first.mul_left 2)).mul_left (factor d)
  have r : L - 3*D + 2*B ≤ factor d * (D - 3*B + 2*d) := by
    apply hasSum_le _ a b
    intro i
    have z := y i
    unfold penalty at z
    linarith only [z]
  unfold adjust
  linarith only [r]

lemma moment_eighth (p : 0 < d) (f : ℝ → ℝ) (t : ℝ) :
    moment d f t 4 ^ 2 = d*moment d f t 8*exp (gapLog d f (2*(2*t))) := by
  have o : (d:ℝ) = exp (log d) := (exp_log (by exact_mod_cast p : 0 < (d:ℝ))).symm
  rw [sq,moment,moment,gapLog,← exp_add]
  conv_rhs => lhs;lhs;rw [o]
  rw [← exp_add,← exp_add]
  push_cast
  congr 1
  ring_nf

#print axioms penalty_double
#print axioms eighth
#print axioms moment_eighth

end YMCS.Five.Exterior.Slab.Band
