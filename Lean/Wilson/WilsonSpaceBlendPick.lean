import WilsonSpaceBlendClose
/-!
# Common compactness for a countable family of spatial and momentum tests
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

variable (h : Palette N b k L F θ) (p q : ℕ)


include h in
theorem Palette.rationals :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p q : ℕ,
      RationalMixed (span N ∘ φ) (ink N b k L F p q ∘ φ) := by
  let S := span N
  let M := fun z : ℕ × ℕ × ℚ => modulus θ (pad (z.2.2:ℝ)) + 2
  let v := fun i z => protect (M z) (ink N b k L F z.1 z.2.1 i (slotAt S z.2.2 i))
  have c : IsCompact {g : ℕ × ℕ × ℚ → ℂ | ∀ z, g z ∈ Metric.closedBall (0:ℂ) |M z|} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have g (i : ℕ) : v i ∈ {w : ℕ × ℕ × ℚ → ℂ |
      ∀ z, w z ∈ Metric.closedBall (0:ℂ) |M z|} := by
    intro z
    rw [Metric.mem_closedBall,dist_zero_right]
    exact protect_bound _ _
  obtain ⟨w,_,φ,f,m⟩ := c.tendsto_subseq g
  refine ⟨φ,f,?_⟩
  intro p q t d
  refine ⟨w (p,q,t),(tendsto_pi_nhds.mp m (p,q,t)).congr' ?_⟩
  filter_upwards [f.tendsto_atTop.eventually (h.bound p q ((h.origin p).prices.samples t) d)]
    with i u
  exact if_pos u


#print axioms Palette.rationals
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
