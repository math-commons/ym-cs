import BeamMask
/-!
# Decay of successive differences excludes spectrum in an open interval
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open scoped ENNReal NNReal BoundedContinuousFunction
variable {n : ℕ} {a : ℝ}

variable {ι : Type*} {l : Filter ι} {U : ι → FiniteMeasure Band} {μ : FiniteMeasure Band}

variable {t s : ℝ}

variable {r K : ℝ}

def Falls (μ : FiniteMeasure Band) (r : ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, heat μ (n+1) - heat μ (n+2) ≤ K*r^n

def Cut (μ : FiniteMeasure Band) (r : ℝ) : Prop :=
  ∀ᵐ x : Band ∂(μ:Measure Band), (x:ℝ) < 1 → (x:ℝ) ≤ r

theorem Falls.beyond (h : Falls μ r) (p : 0 ≤ r) (q : r < s) :
    Cut μ s := by
  obtain ⟨C,H⟩ := h
  have u := p.trans_lt q
  have y := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p u.le)
    ((div_lt_one u).mpr q)).const_mul C
  rw [mul_zero] at y
  have z : (∫ x, mask s x ∂(μ:Measure Band)) ≤ 0 := by
    refine ge_of_tendsto y ?_
    filter_upwards [H] with n d
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos u n),mul_comm]
    exact (mask_bound μ u.le n).trans d
  have k := (integral_eq_zero_iff_of_nonneg (mask_pos s) (mask_int μ s)).mp
    (z.antisymm (integral_nonneg (mask_pos s)))
  filter_upwards [k] with x hx a
  by_contra! b
  have m : 0 < mask s x :=
    mul_pos ((sub_pos.mpr b).trans_le (le_max_left _ _)) (sub_pos.mpr a)
  exact m.ne' hx

theorem Falls.cut (h : Falls μ r) (p : 0 ≤ r) : Cut μ r := by
  obtain ⟨u,_,d,y⟩ := exists_seq_strictAnti_tendsto r
  have a : ∀ᵐ x : Band ∂(μ:Measure Band), ∀ n, (x:ℝ)<1 → (x:ℝ) ≤ u n :=
    ae_all_iff.mpr (fun i => h.beyond p (d i))
  filter_upwards [a] with x hx q
  exact ge_of_tendsto y (Eventually.of_forall (fun i => hx i q))

#print axioms Falls.beyond
#print axioms Falls.cut

end Beam
end YMCS.Torus.WilsonLoop.Time
