import JetCarryFront
/-!
# Restoring the constants in both marks and bounding their product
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
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2} {m : ℝ} {I : Laws M}

def Rule.lead (r : Rule p) (ρ m : ℝ) := r.cap + (r.back m + r.front ρ)
def Rule.bound (r : Rule p) (ρ m z β : ℝ) :=
  r.mixedCap * units z β + (r.lead ρ m * units z β)^2

lemma Rule.lead_pos (r : Rule p) (h : 0 < ρ) (hm : 0 ≤ m) : 0 < r.lead ρ m :=
  add_pos r.cap_pos (add_pos (Rule.back_pos hm) (r.front_pos h))

lemma Rule.bound_pos (r : Rule p) (ρ m : ℝ) (hz : 0 < z) (h : 0 < β) : 0 < r.bound ρ m z β :=
  add_pos_of_pos_of_nonneg (mul_pos r.mixedCap_pos (units_pos hz h)) (sq_nonneg _)

namespace State
variable (d : State r X z Y β)

lemma full (hz : 0 < z) (h : 0 < ρ) (b : 1 ≤ β)
    (v : Back r X z m Y β I) (u : Front ρ I d) (i : Fin 2) :
    PricedField (r.lead ρ m * units z β) (d.φ i) := by
  have a := r.front_pos h
  have q : 0 < β := by linarith
  have z' : r.front ρ * z^3 / β ≤ r.front ρ * units z β := by
    refine (div_le_self (by positivity) b).trans ?_
    unfold units
    rw [mul_pow,← mul_assoc,← mul_assoc]
    calc
      _ ≤ r.front ρ * β * z^3 := by gcongr; exact le_mul_of_one_le_right a.le b
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ b)
  have t := v d i
  rw [norm_sub_rev] at t
  have x := (norm_le_norm_sub_add _ _).trans (add_le_add t ((u i).trans z'))
  refine ⟨(d.regular i).1.meas,fun U => ?_⟩
  rw [Rule.lead,add_mul,add_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add ((d.span i).2 U) x)

lemma priced (hz : 0 < z) (h : 0 < ρ) (hm : 0 ≤ m) (b : 1 ≤ β)
    (v : Back r X z m Y β I) (u : Front ρ I d) :
    PricedField (r.bound ρ m z β) d.observable := by
  have t := d.full hz h b v u
  refine ⟨d.total.1.add ((t 0).1.mul (t 1).1),fun U => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add (d.total.2 U) ?_)
  rw [norm_mul,sq]
  exact mul_le_mul ((t 0).2 U) ((t 1).2 U) (norm_nonneg _)
    (mul_pos (r.lead_pos h hm) (units_pos hz (zero_lt_one.trans_le b))).le

#print axioms full
#print axioms priced
end State
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
