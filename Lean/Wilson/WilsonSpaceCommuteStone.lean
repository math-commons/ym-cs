import WilsonSpaceCommuteSpatial
/-!
# Spatial translations preserve the self-adjoint generator graph
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)


include r m

theorem translated_graph (v : Area) {x y : E} (g : (x,y) ∈ (generator r).graph) :
    (translation u r m v x,translation u r m v y) ∈ (generator r).graph := by
  have d := (generator_iff r x y).mp g
  let T := (translation u r m v).toContinuousLinearEquiv.toContinuousLinearMap
  have a := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) (show
    HasDerivAt (fun t : ℝ => r.evolution t x) (Complex.I • y) 0 from d)
  change HasDerivAt (fun t : ℝ => translation u r m v (r.evolution t x))
    (translation u r m v (Complex.I • y)) 0 at a
  simp only [commute,map_smul] at a
  exact (generator_iff r _ _).mpr a

theorem translated_graph_iff (v : Area) (x y : E) :
    (translation u r m v x,translation u r m v y) ∈ (generator r).graph ↔
      (x,y) ∈ (generator r).graph := by
  refine ⟨fun h => ?_,translated_graph u r m v⟩
  have e := translated_graph u r m (-v) h
  rwa [← group_add,← group_add,neg_add_cancel,group_zero,group_zero] at e

#print axioms translated_graph
#print axioms translated_graph_iff
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
