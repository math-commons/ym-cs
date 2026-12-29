import RateRoom
/-!
# One step preserves an exponential comparison at a prescribed rate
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
structure Pace (a s q E K : ℝ) : Prop where
  dilate : 1 < s
  fits : s ≤ a
  ratio : 1 ≤ q
  price : s ≤ q*(1-2*E)
  charge : 2*s*log q ≤ (s-1)*K

def profile (K μ t : ℝ) := exp (-K-μ*t)

lemma Pace.move (w : Pace a s q E K) (μ t : ℝ) :
    (q^2*profile K μ t)^s ≤ profile K μ (t*s) := by
  have p := one_pos.trans_le w.ratio
  have k := exp_pos (-K-μ*t)
  unfold profile
  rw [Real.rpow_def_of_pos (by positivity),exp_le_exp,
    log_mul (by positivity) (by positivity),log_pow,log_exp]
  push_cast
  linarith only [w.charge]

lemma profile_decrease (i : 0 < μ) (j : t ≤ x) : profile K μ x ≤ profile K μ t :=
  exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left j i.le) _)

theorem Pace.advance (w : Pace a s q E K) (u : Room a q E (profile K μ t))
    (h : Trace F) (p : 0 < t) (m : 0 < μ) (g : Wins F t a (profile K μ t)) :
    Wins F (t*s) a (profile K μ (t*s)) := by
  have i := w.dilate.trans_le w.fits
  obtain ⟨v,x,y,b,c⟩ := u.edges i w.dilate.le w.ratio w.price
  have e := profile_decrease (K:=K) m (le_mul_of_one_le_right p.le w.dilate.le)
  exact stride h p i w.dilate w.fits v x y g b c
    ⟨(exp_pos _).le,e.trans_lt v.2⟩ (w.move μ t)

theorem Pace.iterate (w : Pace a s q E K) (u : Room a q E (profile K μ t))
    (h : Trace F) (p : 0 < t) (m : 0 < μ) (g : Wins F t a (profile K μ t)) (n : ℕ) :
    Wins F (t*s^n) a (profile K μ (t*s^n)) := by
  have i := w.dilate.trans_le w.fits
  have j := one_pos.trans w.dilate
  induction n with
  | zero => simpa using g
  | succ n ih =>
    have e := profile_decrease (K:=K) m (le_mul_of_one_le_right p.le (one_le_pow₀ w.dilate.le (n:=n)))
    rw [pow_succ,← mul_assoc]
    exact w.advance (u.down i (exp_pos _).le e) h (by positivity) m ih

#print axioms Pace.move
#print axioms Pace.advance
#print axioms Pace.iterate
end YMCS.Marked.FiniteLevel.Rectangle.Quant
