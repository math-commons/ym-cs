import WilsonEnvelope
/-!
# One subsequence on every rational time for countably many Wilson profiles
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


def DenseData (S : ℕ → ℕ) (v : ℕ → ℤ → ℝ) :=
    ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
      ∃ y : ℝ, Tendsto (fun i => v i (slotAt S q i)) atTop (𝓝 y)

theorem rational_profiles {A : Type*} [Countable A] (S : ℕ → ℕ) (v : A → ℕ → ℤ → ℝ)
    (p : ∀ a, Ready θ S (v a) atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a, DenseData (S ∘ φ) (v a ∘ φ) := by
  let u := fun i : ℕ => fun z : A × ℚ => save S (v z.1) θ i z.2
  have c : IsCompact {g : A × ℚ → ℝ |
      ∀ z, g z ∈ Metric.closedBall (0:ℝ) |modulus θ (pad (z.2:ℝ))|} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have g (i : ℕ) : u i ∈ {w : A × ℚ → ℝ |
      ∀ z, w z ∈ Metric.closedBall (0:ℝ) |modulus θ (pad (z.2:ℝ))|} := by
    intro z
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact save_bound S (v z.1) θ i z.2
  obtain ⟨w,_,φ,h,m⟩ := c.tendsto_subseq g
  refine ⟨φ,h,?_⟩
  intro a q d
  refine ⟨w (a,q),(tendsto_pi_nhds.mp m (a,q)).congr' ?_⟩
  exact h.tendsto_atTop.eventually ((p a).saved d)

#print axioms DenseData
#print axioms rational_profiles
end YMCS.Torus.WilsonLoop.Profile
