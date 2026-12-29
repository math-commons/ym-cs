import BeamHeat
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
/-!
# Simultaneous subsequence selection for a countable family of endpoint channels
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

theorem simultaneous {L : Type} [Countable L] (U : ℕ → L → FiniteMeasure Band)
    (b : ∀ i x, heat (U i x) 0 ≤ 12) :
    ∃ (φ : ℕ → ℕ) (ν : L → FiniteMeasure Band), StrictMono φ ∧
      ∀ x, Tendsto (fun j => U (φ j) x) atTop (𝓝 (ν x)) := by
  let S := Set.Icc (0:ℝ≥0) 12
  let Y := S × ProbabilityMeasure Band
  have v (i x) : (U i x).mass ≤ 12 := by
    have a := b i x
    rw [heat_zero] at a
    exact NNReal.coe_le_coe.mp (by norm_num; exact a)
  let f (i : ℕ) (x : L) : Y :=
    (⟨(U i x).mass,by positivity,v i x⟩,(U i x).normalize)
  let g (y : Y) := y.1.val • y.2.toFiniteMeasure
  have h : Continuous g := (continuous_subtype_val.comp continuous_fst).smul
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd)
  obtain ⟨y,_,φ,p,w⟩ := (isCompact_univ (X:=L → Y)).tendsto_subseq (x:=f)
    (fun _ => Set.mem_univ _)
  refine ⟨φ,fun x => g (y x),p,fun x => ?_⟩
  have z := ((h.comp (continuous_apply x)).tendsto y).comp w
  exact z.congr (fun i => (U (φ i) x).self_eq_mass_smul_normalize.symm)

#print axioms simultaneous

end Beam
end YMCS.Torus.WilsonLoop.Time
