import WilsonSpaceSplitTime
/-!
# Both spatial sectors are invariant under real-time evolution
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


def project (r : Represents (shelf R) u.positive u.time φ)
    (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    (z : Represents W g c ψ) : D →L[ℂ] E :=
  ContinuousLinearMap.adjoint (includeStock u r w z).toContinuousLinearMap

def remainder (r : Represents (shelf R) u.positive u.time φ)
    (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    (z : Represents W g c ψ) : D →L[ℂ] D :=
  ContinuousLinearMap.id ℂ D -
    (includeStock u r w z).toContinuousLinearMap.comp (project u r w z)

include r w z

theorem project_dual (x : E) (y : D) :
    ⟪x,project u r w z y⟫_ℂ = ⟪includeStock u r w z x,y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem project_time (t : ℝ) (y : D) :
    project u r w z (z.evolution t y) = r.evolution t (project u r w z y) := by
  apply ext_inner_left ℂ
  intro x
  rw [project_dual,← evolve_dual,← include_time,← project_dual,evolve_dual]

theorem remainder_value (y : D) :
    remainder u r w z y = y - includeStock u r w z (project u r w z y) := rfl

theorem remainder_time (t : ℝ) (y : D) :
    remainder u r w z (z.evolution t y) = z.evolution t (remainder u r w z y) := by
  rw [remainder_value,project_time,include_time,remainder_value,map_sub]

#print axioms project_dual
#print axioms project_time
#print axioms remainder_time
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
