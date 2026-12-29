import BeamEdges
/-!
# Activity at any two positive times detects the entire interior spectrum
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

def active : Set Band := {x | 0 < (x:ℝ) ∧ (x:ℝ) < 1}

lemma kernel_int (μ : FiniteMeasure Band) (p : 0 ≤ t) :
    Integrable (fun x : Band => (x:ℝ)^t) (μ:Measure Band) :=
  (smooth_kernel p).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem activity (μ : FiniteMeasure Band) (p : 0 < s) (q : s < t) :
    heat μ t < heat μ s ↔ 0 < (μ:Measure Band) active := by
  have a := p.trans q
  let g := fun x : Band => (x:ℝ)^s - (x:ℝ)^t
  have h (x : Band) : 0 ≤ g x ∧ (g x ≠ 0 ↔ x ∈ active) := by
    change 0 ≤ (x:ℝ)^s - (x:ℝ)^t ∧ ((x:ℝ)^s - (x:ℝ)^t ≠ 0 ↔
      0 < (x:ℝ) ∧ (x:ℝ) < 1)
    rcases x.2.1.eq_or_lt with u|u
    · rw [← u]
      simp [Real.zero_rpow p.ne',Real.zero_rpow a.ne']
    rcases x.2.2.eq_or_lt with v|v
    · rw [v]
      simp
    have k : 0 < g x := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt u v q)
    exact ⟨k.le,iff_of_true k.ne' ⟨u,v⟩⟩
  have e : Function.support g = active := Set.ext (fun x => (h x).2)
  have y := integral_pos_iff_support_of_nonneg (f:=g) (fun x => (h x).1)
    ((kernel_int μ p.le).sub (kernel_int μ a.le))
  rw [e] at y
  unfold g at y
  rw [integral_sub (kernel_int μ p.le) (kernel_int μ a.le),sub_pos] at y
  exact y

#print axioms activity

end Beam
end YMCS.Torus.WilsonLoop.Time
