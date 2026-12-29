import BeamTrim
import Mathlib.MeasureTheory.Measure.Prokhorov
/-!
# The positive atomic measure in physical time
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

def heat (μ : FiniteMeasure Band) (t : ℝ) := ∫ x, (x:ℝ)^t ∂(μ:Measure Band)

def frequency (b : 0 < a) (x : Band) : Band :=
  ⟨(x:ℝ) ^ a⁻¹, Real.rpow_nonneg x.2.1 _,Real.rpow_le_one x.2.1 x.2.2 (by positivity)⟩

lemma read_frequency (b : 0 < a) (x : Band) (j : ℕ) :
    (frequency b x).val ^ (a * j) = x.val ^ j := by
  change (x.val ^ a⁻¹) ^ (a*j) = _
  rw [← Real.rpow_mul x.2.1,inv_mul_cancel_left₀ b.ne',Real.rpow_natCast]

variable (D : Table n) {c : ℝ}

def atoms (b : 0 < a) (c : ℝ) : FiniteMeasure Band :=
  ⟨∑ i : D.label, ENNReal.ofReal (c * D.weight i) •
      Measure.dirac (frequency b (D.rate i)),by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr (fun i _ => by simp)⟩

lemma read_atoms (b : 0 < a) (z : 0 ≤ c) (j : ℕ) :
    heat (atoms D b c) (a*j) = c * D.trim j := by
  unfold heat atoms
  change (∫ x : Band, x.val ^ (a*j) ∂∑ i : D.label,
      ENNReal.ofReal (c * D.weight i) • Measure.dirac (frequency b (D.rate i))) = _
  rw [integral_finsetSum_measure,Table.trim,mul_sum]
  · refine sum_congr rfl (fun i _ => ?_)
    rw [integral_smul_measure,integral_dirac,read_frequency,ENNReal.toReal_ofReal
      (mul_nonneg z (D.weight_pos i)),smul_eq_mul,mul_assoc]
  · intro i _
    have w : 0 ≤ a*j := by positivity
    haveI : IsFiniteMeasure (ENNReal.ofReal (c * D.weight i) •
        Measure.dirac (frequency b (D.rate i))) := ⟨by simp⟩
    exact ((by fun_prop : Continuous (fun x : Band => (x:ℝ)^(a*j)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

#print axioms read_frequency
#print axioms read_atoms

end Beam
end YMCS.Torus.WilsonLoop.Time
