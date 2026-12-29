import WilsonMomentSites
import BeamMove
import LoopTimeAuxCCUnique
/-!
# Folding both halves of the thermal spectrum onto a single compact interval
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}


def delta (n m : ℕ) := (m:ℝ)/width n

def scale (x : ℝ) := if x=0 then 1 else min x x⁻¹

lemma scale_pos (e : 0 ≤ x) : 0 < scale x := by
  by_cases z : x=0
  · simp [scale,z]
  have u := lt_of_le_of_ne e (Ne.symm z)
  rw [scale,if_neg z]
  exact lt_min u (inv_pos.mpr u)

lemma scale_le (x : ℝ) : scale x ≤ 1 := by
  by_cases z : x=0
  · simp [scale,z]
  rw [scale,if_neg z]
  rcases le_total x 1 with h|h
  · exact (min_le_left _ _).trans h
  exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)

def bead (n : ℕ) (e : 0 ≤ x) : Band :=
  ⟨(scale x) ^ width n, (Real.rpow_pos_of_pos (scale_pos e) _).le,
    Real.rpow_le_one (scale_pos e).le (scale_le x) (width_pos n).le⟩

lemma bead_pos (n : ℕ) (e : 0 ≤ x) : 0 < (bead n e).val :=
  Real.rpow_pos_of_pos (scale_pos e) _

lemma bead_power (n m : ℕ) (e : 0 ≤ x) :
    (bead n e).val ^ delta n m = (scale x)^m := by
  change ((scale x) ^ width n) ^ delta n m = _
  rw [← Real.rpow_mul (scale_pos e).le,delta,mul_div_cancel₀ _ (width_pos n).ne',
    Real.rpow_natCast]

lemma folded (m : ℕ) (h : 0 < x) :
    (scale x)^m + ((scale x)^m)⁻¹ = x^m+(x^m)⁻¹ := by
  rw [scale,if_neg h.ne']
  rcases le_total x x⁻¹ with q|q
  · rw [min_eq_left q]
  rw [min_eq_right q,inv_pow,inv_inv,add_comm]

theorem bead_pair (e : 0 ≤ x) (u : m < n) :
    x^n * ((bead n e).val ^ delta n m + (bead n e).val ^ (-delta n m)) =
      x^(n+m) + x^(n-m) := by
  rcases e.eq_or_lt with h|h
  · subst x
    rw [zero_pow (show n ≠ 0 by omega),zero_pow (show n+m ≠ 0 by omega),
      zero_pow (show n-m ≠ 0 by omega),zero_mul,add_zero]
  rw [Real.rpow_neg (bead_pos n e).le,bead_power,folded m h,mul_add,
    pow_add,← div_eq_mul_inv]
  congr 1
  exact (div_eq_iff (pow_pos h m).ne').mpr (by rw [← pow_add,Nat.sub_add_cancel u.le])

#print axioms scale_pos
#print axioms scale_le
#print axioms bead_pos
#print axioms bead_power
#print axioms folded
#print axioms bead_pair
end YMCS.Torus.WilsonLoop.Profile.Quadrature
