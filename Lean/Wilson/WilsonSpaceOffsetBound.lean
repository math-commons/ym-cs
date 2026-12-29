import WilsonSpaceOffsetProject
/-!
# All moving-point subsequential limits lie in a closed disk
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

variable {v : ∀ i, Plane.Base (N i)} {a₁ : Area}
    (j : Tendsto (fun i => chart _ (v i)) atTop (𝓝 a₁))
variable {d : ℕ → ℕ} (l : Tendsto d atTop atTop) {Y : ℕ → ℕ → ℝ → ℂ}
    (a' : Records (N ∘ d) (b ∘ d) k (offsetSites L p ∘ d)
      (fun i => offsetWeights N v (d i)) Y)

def smoothPart (r : Represents (shelf R) u.positive u.time φ) (m : RefinesSpace N)
    (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    (z : Represents W g c ψ) (p q : ℕ) (s t : Date) (a : Area) :=
  ⟪retained u r w z q s,translation u r m (-a) (retained u r w z p t)⟫_ℂ

def missing (r : Represents (shelf R) u.positive u.time φ)
    (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    (z : Represents W g c ψ) (p q : ℕ) (s t : Date) :=
  ‖residual u r w z q s‖ * ‖residual u r w z p t‖

include r m w z j l a'

theorem offset_bound (q : ℕ) (s t : Date) :
    dist (Y 0 (2*q+1) ((s.val+t.val)/2) - 1) (smoothPart u r m w z p q s t a₁)
      ≤ missing u r w z p q s t := by
  have c₀ := (offset_palette u.tests p v).pull l
  obtain ⟨A,ia,ja,ma,χ,z'⟩ := hilbert (a'.centered c₀) (a'.continuous c₀)
  obtain ⟨J,b⟩ := offset_embed u w z l a' z'
  have o := (offset_moving u r m w z j l a' z' b t).distance (offset_fixed u r w z b q s)
  rw [z'.packet_pair s.2 t.2] at o
  exact o

#print axioms smoothPart
#print axioms missing
#print axioms offset_bound
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
