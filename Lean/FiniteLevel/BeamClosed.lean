import BeamSandwich
import BeamApprox
/-!
# The spectral inequalities persist as the polynomial cutoff is removed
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

lemma Fits.limit [NeBot l] (b : 0 < a)
    {g : Aux.T n → ℝ} {w : ι → Aux.T n → ℝ}
    (h : ∀ i, Fits a (w i) (U i)) (u : Tendsto U l (𝓝 μ))
    (y : ∀ t, Tendsto (fun i => w i t) l (𝓝 (g t))) :
    Fits a g μ := by
  have v (t : Aux.T n) :=
    (y t).sub (heat_tendsto u (show 0 ≤ a*t.val by positivity))
  refine ⟨?_,fun t => ge_of_tendsto (v t) (Eventually.of_forall fun i => (h i).lower t),
    fun t => le_of_tendsto_of_tendsto ((v t).const_mul _) ((y _).const_mul _)
      (Eventually.of_forall fun i => (h i).upper t)⟩
  exact tendsto_nhds_unique (heat_tendsto u le_rfl) ((y 0).congr fun i => (h i).mass.symm)

theorem closure [NeBot l] (b : 0 < a) {w : ι → Aux.T n → ℝ} {g : Aux.T n → ℝ}
    (h : ∀ i, Fits a (w i) (U i)) (y : ∀ t, Tendsto (fun i => w i t) l (𝓝 (g t))) :
    ∃ μ, Fits a g μ := by
  have r : ∀ᶠ i in l, heat (U i) 0 ≤ |g 0|+1 := by
    filter_upwards [(y 0).eventually (ge_mem_nhds
      ((le_abs_self (g 0)).trans_lt (lt_add_of_pos_right _ zero_lt_one)))] with i z
    rw [(h i).mass]
    exact z
  obtain ⟨ν,L,t,m,d⟩ := extract (by positivity) r
  exact ⟨ν,Fits.limit b h d (fun j => (y j).mono_left m)⟩

#print axioms Fits.limit
#print axioms closure

end Beam
end YMCS.Torus.WilsonLoop.Time
