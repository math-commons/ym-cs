import WilsonSpaceSplitCriterion
/-!
# The projected sectors reduce the self-adjoint generator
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

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


include r w z

theorem retained_graph {x y : D} (h : (x,y) ∈ (generator z).graph) :
    (project u r w z x,project u r w z y) ∈ (generator r).graph := by
  have d := (generator_iff z x y).mp h
  let T := project u r w z
  have a := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) (show
    HasDerivAt (fun t : ℝ => z.evolution t x) (Complex.I • y) 0 from d)
  change HasDerivAt (fun t : ℝ => project u r w z (z.evolution t x))
    (project u r w z (Complex.I • y)) 0 at a
  simp only [project_time,map_smul] at a
  exact (generator_iff r _ _).mpr a

theorem residual_graph {x y : D} (h : (x,y) ∈ (generator z).graph) :
    (remainder u r w z x,remainder u r w z y) ∈ (generator z).graph := by
  have d := (generator_iff z x y).mp h
  let T := remainder u r w z
  have a := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) (show
    HasDerivAt (fun t : ℝ => z.evolution t x) (Complex.I • y) 0 from d)
  change HasDerivAt (fun t : ℝ => remainder u r w z (z.evolution t x))
    (remainder u r w z (Complex.I • y)) 0 at a
  simp only [remainder_time,map_smul] at a
  exact (generator_iff z _ _).mpr a

#print axioms retained_graph
#print axioms residual_graph
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
