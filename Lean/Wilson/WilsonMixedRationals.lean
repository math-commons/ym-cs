import WilsonMixedSlab
/-!
# Extracting one subsequence for every complex mixed entry and rational date
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

open Time YMCS.Marked
variable {N₁ : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N₁ i)}
    {p q : ℕ} {A : Type} [Fintype A] {G : ℝ → ℂ}
    (h : MixedData N₁ b k C θ atTop)


def RationalMixed (S : ℕ → ℕ) (v : ℕ → ℤ → ℂ) :=
  ∀ t : ℚ, (t:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
    ∃ y : ℂ, Tendsto (fun i => v i (slotAt S t i)) atTop (𝓝 y)

def protect (M : ℝ) (z : ℂ) := if ‖z‖ ≤ M then z else 0

lemma protect_bound (M : ℝ) (z : ℂ) : ‖protect M z‖ ≤ |M| := by
  unfold protect
  split
  · exact (by assumption : ‖z‖ ≤ M).trans (le_abs_self _)
  simp

include h in
theorem MixedData.rationals :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p q : ℕ,
      RationalMixed (span N₁ ∘ φ) (mix N₁ b k C p q ∘ φ) := by
  let S := span N₁
  let M := fun z : ℕ × ℕ × ℚ => modulus θ (pad (z.2.2:ℝ))
  let v := fun i z => protect (M z) (mix N₁ b k C z.1 z.2.1 i (slotAt S z.2.2 i))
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
  filter_upwards [f.tendsto_atTop.eventually (h.bound p q ((h p).prices.samples t) d)]
    with i u
  exact if_pos u

#print axioms RationalMixed
#print axioms protect_bound
#print axioms MixedData.rationals
end YMCS.Torus.WilsonLoop.Profile
