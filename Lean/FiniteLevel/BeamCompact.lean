import BeamAtoms
/-!
# Compactness of the positive measures after normalization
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

lemma heat_zero (μ : FiniteMeasure Band) : heat μ 0 = μ.mass := by
  simp only [heat,Real.rpow_zero,integral_const,measureReal_def,smul_eq_mul,mul_one,
    ← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

lemma heat_tendsto (h : Tendsto U l (𝓝 μ)) {t : ℝ} (a : 0 ≤ t) :
    Tendsto (fun i => heat (U i) t) l (𝓝 (heat μ t)) := by
  let g : ContinuousMap Band ℝ := ⟨fun u => (u:ℝ)^t,continuous_subtype_val.rpow_const (fun _ => .inr a)⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfCompact g)

lemma extract [NeBot l] {c : ℝ} (p : 0 ≤ c)
    (h : ∀ᶠ i in l, heat (U i) 0 ≤ c) :
    ∃ (μ : FiniteMeasure Band) (L : Filter ι), NeBot L ∧ L ≤ l ∧ Tendsto U L (𝓝 μ) := by
  let s := {ν : FiniteMeasure Band | ν.mass ≤ (⟨c,p⟩:ℝ≥0)}
  have a : Filter.map U l ≤ 𝓟 s := by
    rw [le_principal_iff,Filter.mem_map]
    filter_upwards [h] with i z
    rw [heat_zero] at z
    exact NNReal.coe_le_coe.mp z
  obtain ⟨ν,_,d⟩ := (isCompact_setOf_finiteMeasure_le_of_compactSpace Band ⟨c,p⟩).exists_mapClusterPt a
  exact ⟨ν,comap U (𝓝 ν) ⊓ l,neBot_inf_comap_iff_map'.mpr d,inf_le_right,
    tendsto_comap.mono_left inf_le_left⟩

#print axioms heat_zero
#print axioms heat_tendsto
#print axioms extract

end Beam
end YMCS.Torus.WilsonLoop.Time
