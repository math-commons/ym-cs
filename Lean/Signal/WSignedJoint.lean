import WSignedPositions
import WSignedDecomposition
/-! Every refinement admits a common extraction for continuous tests, separated pairs and the sharp signal. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

open SpectralOrder BandSignal
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {W : ℕ → ℕ → ℝ → ℂ} {p : ℕ} {m : Index} {c γ r w ε : ℝ}

structure Joint (l : ℕ+) (j : ℤ) (h : ℕ+) (θ z : ℝ) (s : ℕ → ℝ) (φ : ℕ → ℕ)
    (R : Responses) (W : ℕ → ℕ → ℝ → ℂ) (C : ℕ → ℕ → Date × Area → ℂ) : Prop where
  space : RefinesSpace (Mesh l h ∘ φ)
  tests : TorusLimit (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) j.natAbs (probeLengths l h.val s ∘ φ) θ R
  origin : Records (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) j.natAbs
    (sidesWithPoint (probeLengths l h.val s ∘ φ)) (weightsWithPoint (Mesh l h ∘ φ)) W
  response : ∀ p q, Response (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) j.natAbs
    (probeLengths l h.val s ∘ φ) p q (s p/10) (s q/10) (C p q)
  position : ∀ p q, Position (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) j
    (probeLengths l h.val s ∘ φ) p q (s p/10) (s q/10) (orient j ∘ C p q)
  spatial : SpectralOrder.Decomposition (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) j.natAbs
    (probeLengths l h.val s ∘ φ) θ R W C

theorem choose_joint (d : Regime l j.natAbs h t θ α z) (a : t ≤ 1)
    (s : ℕ → ℝ) (v : ∀ p, s p ∈ Set.Ioc (0:ℝ) t)
    {φ : ℕ → ℕ} (y : StrictMono φ) :
    ∃ ψ R W C, StrictMono ψ ∧ Joint l j h θ z s (φ ∘ ψ) R W C := by
  have aperture : Aperture (Mesh l h ∘ φ) (ScaleAt l h z ∘ φ) j.natAbs
      (probeLengths l h.val s ∘ φ) θ := fun i => (d.1.fixed (v i)).pull y.tendsto_atTop
  obtain ⟨ψ,R,W,g,A,H⟩ := joint_choice aperture
  have m := space_mesh (h:=h) d.1.scale (y.comp g)
  obtain ⟨E,i,j₁,c,x,B⟩ := A.space
  obtain ⟨D,i',j',c',g',Z,_⟩ := A.tests.with_point.reconstruct d.1.small H
  have r (i j : ℕ) := response_kernel A B m H Z
    (cube_setting d.1.scale (y.comp g) a v A d.1.small i j)
  exact ⟨ψ,R,W,fun p q x => smoothPart A B m H Z p q x.1 x.1 x.2,
    g,m,A,H,r,(fun p q => position (r p q)),decomposition A B m H Z d.1.small⟩

#print axioms choose_joint

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
