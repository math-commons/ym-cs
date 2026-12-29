import WilsonSpaceSourceIsometry
/-!
# Regular point vectors and the orthogonal residual invisible to spatial smearing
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


def retained (r : Represents (shelf R) u.positive u.time φ)
    (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    (z : Represents W g c ψ) (p : ℕ) (t : Date) : E :=
  ContinuousLinearMap.adjoint (includeStock u r w z).toContinuousLinearMap
    (packet ψ (2*p) t.val)

def residual (r : Represents (shelf R) u.positive u.time φ)
    (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    (z : Represents W g c ψ) (p : ℕ) (t : Date) : D :=
  packet ψ (2*p) t.val - includeStock u r w z (retained u r w z p t)

include r w z

theorem retained_pair (p : ℕ) (t : Date) (x : E) :
    ⟪x,retained u r w z p t⟫_ℂ =
      ⟪includeStock u r w z x,packet ψ (2*p) t.val⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem residual_pair (p : ℕ) (t : Date) (x : E) :
    ⟪includeStock u r w z x,residual u r w z p t⟫_ℂ = 0 := by
  rw [residual,inner_sub_right,← retained_pair,LinearIsometry.inner_map_map,sub_self]

theorem budget_split (p : ℕ) (t : Date) :
    ‖retained u r w z p t‖ ^ 2 + ‖residual u r w z p t‖ ^ 2 = (W (2*p) (2*p) t.val).re - 1 := by
  have h := residual_pair u r w z p t (retained u r w z p t)
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [residual,add_comm,sub_add_cancel,LinearIsometry.norm_map] at e
  simp only [← sq] at e
  rw [residual,← e,z.packet_square t.2]

#print axioms retained_pair
#print axioms residual_pair
#print axioms budget_split
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
