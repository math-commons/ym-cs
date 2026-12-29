import LoopTimeSummation
/-!
# Applying the signed strip bound at each radius of the same Wilson ribbon
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

variable {s c : ℝ} {q : Weight N} {L : ℕ} {S : Finset (Place N)}

def Inside (S : Finset (Place N)) (r : ℝ) (q : Weight N) : Prop :=
  ∀ U, q U ≠ 0 → ∀ e ∈ S, SiteCut.mark true e U < 2*r

lemma inside_mask (p : 0 < r) (S : Finset (Place N)) : Inside S r (mask r S) :=
  fun _ h => cut_small p h

lemma inside_band (p : 0 < r) (v : r ≤ s) (S : Finset (Place N)) :
    Inside S s (mask s S - mask r S) := by
  intro U h
  rw [ContinuousMap.sub_apply] at h
  by_cases e : mask s S U = 0
  · have b : mask r S U ≠ 0 := fun w => h (by rw [e,w,sub_self])
    exact fun i m => (inside_mask p S U b i m).trans_le
      (mul_le_mul_of_nonneg_left v (by norm_num))
  exact inside_mask (p.trans_le v) _ _ e

lemma band_control {R T : ℝ}
    (a : Controlled β k R (mask s S - 1)) (b : Controlled β k T (mask r S - 1)) :
    Controlled β k (R+T) (mask s S - mask r S) := by
  simpa only [sub_sub_sub_cancel_right] using a.sub b

lemma first_control (d : EvenBox N) (a : Controlled β k (rate 0) (mask s S - 1)) :
    Controlled β k 2 (mask s S) := by
  have e := a.sub (controlled_one d _ _).neg
  rw [sub_neg_eq_add,sub_add_cancel,rate,pow_zero] at e
  exact_mod_cast e

def square (C : Spatial N) (Y : List (Layer N 2)) :=
  increment (insertion C 0) (insertion C 1) Y

lemma band_bound {n : ℕ} {R : ℝ} (C : Spatial N) (Y : List (Layer N 2))
    (d : 0 < β) (p : 0 ≤ c) (a : 0 < L) (u : C.word.length ≤ L)
    (b : Inside (flags C.point C.word) (radius β c L n) q)
    (h : Controlled β k R q) :
    ‖mean β k (square C Y * q)‖ ≤ prefactor β L * (base c L + n) * R := by
  have z := radius_pos d p L n
  have g : Strip (insertion C 0) (insertion C 1)
      (L * Real.sqrt (4*radius β c L n)) q := by
    intro U e
    exact (bound z U C (b U e)).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast u) (Real.sqrt_nonneg _))
  exact (thin (by positivity) g (insertion_real _ _) (insertion_real _ _) h Y).trans_eq
    (constants _ _ _ _ _ d p)

end Ribbon

#print axioms Ribbon.inside_mask
#print axioms Ribbon.inside_band
#print axioms Ribbon.band_control
#print axioms Ribbon.first_control
#print axioms Ribbon.band_bound

end YMCS.Torus.WilsonLoop.Time
