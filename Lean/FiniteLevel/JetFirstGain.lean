import ParityCarryTheorem
/-!
# Use the exponential separation to lower the one-point weight
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster
variable {r : Rule p} {X : Locations 2} {z R ρ m T γ ξ G C : ℝ}
  {I J : Laws M} {W : Laws N} {j n : ℕ} {s : Sample} {initial : Frame r X z → Prop}

open YMCS.Curvature.Scales
variable (r)

def shrink (z F : ℝ) (d : ℕ) := z / F^(d+2)

lemma shrink_pos (hz : 0 < z) (h : 0 < F) (d : ℕ) : 0 < shrink z F d := by
  unfold shrink
  positivity

lemma shrink_le (hz : 0 < z) (h : 1 ≤ F) (d : ℕ) : shrink z F d ≤ z :=
  div_le_self hz.le (one_le_pow₀ h)

lemma shrink_units (h : 0 < F) (d : ℕ) :
    units (shrink z F d) F = z^3 / F^(3*d+2) := by
  unfold units shrink
  rw [pow_add F d,pow_add F (3*d),mul_comm 3 d,pow_mul]
  field_simp

theorem bond_gain (hz : 0 < z) (d : ℕ) :
    ∀ᶠ F : ℝ in atTop, r.bond z F ≤ r.leaf (shrink z F d) F := by
  have t := mul_pos r.decay hz
  have hd := r.size
  have hh := r.H_pos
  let j := (d+2)*3
  filter_upwards [eventually_ge_atTop (r.H * YMCS.Curvature.Scales.price (r.c*z) (j+1) / r.D),
    eventually_ge_atTop r.threshold] with F e h
  have hf := r.floor.trans_le (r.threshold_floor.trans h)
  have q := (div_le_iff₀ hd).mp e
  have u := (mul_le_mul_of_nonneg_left (monomial t hf.le (j+1)) hh.le).trans q
  rw [pow_succ,mul_right_comm _ F,← mul_assoc, mul_assoc r.c, mul_comm F r.D] at u
  have a := le_of_mul_le_mul_right u hf
  have b := (r.mult_bounds h).1
  have x := units_pos hz hf
  have k : units (shrink z F d) F = units z F / F^j := by
    unfold units shrink j
    rw [pow_mul]
    field_simp
  rw [Rule.bond,Rule.leaf,k]
  calc
    _ = (r.H * (F^j * exp (-(r.c*(z*F))))) * (units z F / F^j) * r.mult F := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity))
      (zero_le_one.trans b)

#print axioms shrink_units
#print axioms bond_gain
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
