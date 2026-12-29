import WilsonSpaceSourceAlign
/-!
# The smeared space isometrically embeds in the space retaining sharp probes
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


def stockPacket (φ : Point → E) (x : ℕ × Date) := packet φ x.1 x.2.val

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma stock_range (φ : Point → E) : Set.range (stockPacket φ) = realStock φ := by
  ext x
  simp [stockPacket,realStock]

include r z w

theorem embed_stock :
    ∃ J : E →ₗᵢ[ℂ] D, ∀ p : ℕ, ∀ d : Date,
      J (packet φ p d.val) = packet ψ (2*p+1) d.val := by
  have a : Dense (Submodule.span ℂ (Set.range (stockPacket φ)) : Set E) := by
    rw [stock_range]
    exact dense_realStock r
  let V := fun x : ℕ × Date => packet ψ (2*x.1+1) x.2.val
  have eq (x y : ℕ × Date) : ⟪V x,V y⟫_ℂ = ⟪stockPacket φ x,stockPacket φ y⟫_ℂ := by
    have d : (x.2.val+y.2.val)/2 ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨by linarith [x.2.2.1,y.2.2.1],by linarith [x.2.2.2,y.2.2.2]⟩
    rw [stockPacket,stockPacket]
    exact (z.packet_pair x.2.2 y.2.2).trans
      ((congrArg (· - 1) (alignment u w y.1 x.1 d)).trans (r.packet_pair x.2.2 y.2.2).symm)
  obtain ⟨J,h⟩ := Time.Mixed.embed a eq
  exact ⟨J,fun p d => h (p,d)⟩

def includeStock (r : Represents (shelf R) u.positive u.time φ)
    (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    (z : Represents W g c ψ) : E →ₗᵢ[ℂ] D :=
  (embed_stock u r w z).choose

theorem include_packet (p : ℕ) (s : Date) :
    includeStock u r w z (packet φ p s.val) = packet ψ (2*p+1) s.val :=
  (embed_stock u r w z).choose_spec p s

#print axioms stock_range
#print axioms embed_stock
#print axioms include_packet
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
