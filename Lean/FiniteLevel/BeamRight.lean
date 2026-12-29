import BeamArcs
/-!
# Joint limits measured from each physical source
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


variable {L : Type} [Countable L] {m : ℕ → ℕ} {a : ℕ → ℝ}
    (C : ∀ i, L → Channel (m i))
theorem from_sources (b : ∀ i, 0 < a i) (w : Tendsto (fun i => a i * m i) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (ν : L → FiniteMeasure Band), StrictMono φ ∧
      ∀ x : L, heat (ν x) 0 ≤ 12 ∧
        Tendsto (fun i => (C (φ i) x).arc 0) atTop (𝓝 (heat (ν x) 0)) ∧
        ∀ t : ℝ, 0 < t → ∀ j : ∀ i, Aux.T (m (φ i)),
          Tendsto (fun i => a (φ i) * (j i).val) atTop (𝓝 t) →
          Tendsto (fun i => (C (φ i) x).arc (j i)) atTop (𝓝 (heat (ν x) t)) := by
  choose U h using fun i x => (C i x).arc_law (b i)
  have q (i x) : heat (U i x) 0 ≤ 12 := (h i x).mass.le.trans ((C i x).arc_upper 0)
  obtain ⟨φ,ν,d,y⟩ := simultaneous U q
  refine ⟨φ,ν,d,fun x => ?_⟩
  have z := (heat_tendsto (y x) le_rfl).congr (fun i => (h (φ i) x).mass)
  refine ⟨le_of_tendsto z (Eventually.of_forall fun i => (C (φ i) x).arc_upper _),
    z,fun t p j v => ?_⟩
  exact sequence_limit (fun i => h (φ i) x) (fun i => (C (φ i) x).arc_upper _)
    (fun i => b (φ i)) (w.comp d.tendsto_atTop) (y x) p j v

#print axioms from_sources

end Beam
end YMCS.Torus.WilsonLoop.Time
