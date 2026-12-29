import StripCutSample
/-! From the scalar test to an iterated limit of the exact signed path integral for bounded slices. The inner subsequence may depend on the spatial torus. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
open MeasureTheory
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ} {S : Spectrum (box G R)}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ} {Z : ℕ → ℕ → ℝ → ℝ}
    {ρ : ℕ → FiniteMeasure ℝ}

structure Iterated (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (μ : ℝ) (σ : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ) (Z : ℕ → ℕ → ℝ → ℝ) (ρ : ℕ → FiniteMeasure ℝ) : Prop where
  mesh : ∀ i, StrictMono (σ i)
  volume : StrictMono φ
  inner : ∀ j i (b : ℝ), 0 < b → b < L i →
    Tendsto (sampledPair g k (U j i) (L i) b ∘ σ i) atTop (𝓝 (Z j i b : ℂ))
  outer : ∀ j (b : ℝ), 0 < b → Tendsto (fun i => Z j (φ i) b) atTop
    (𝓝 (∫ x, exp (-b*x) ∂(ρ j : Measure ℝ)))
  support : ∀ j, ∀ᵐ x ∂(ρ j : Measure ℝ), 0 ≤ x
  excluded : ∀ j, (ρ j : Measure ℝ) (Set.Ioo 0 (μ/2)) = 0

def PhysicalPairs (g : ℝ) (k : ℤ) (R μ : ℝ) :=
  ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∀ U : FamilyTests α R L, ∃ σ φ Z ρ, Iterated g k U μ σ φ Z ρ

theorem combine (r : 0 < R) (d : FixedPairs g k G R S) (f : Common (box G R) μ) :
    PhysicalPairs g k R μ := by
  intro α p e L a l U
  obtain ⟨σ,P,z,b,t⟩ := fixed_list d p e r a U
  obtain ⟨φ,ν,q,y⟩ := f S L P (fun _ => 0) l (fun j => Or.inl (b j))
  exact ⟨σ,φ,fun j => corr S L (P j) μ 0,fun j => spectral (ν j),z,q,fun j i => t j i μ,
    fun j => (y j).represented,fun j => (y j).support,fun j => (y j).excluded⟩

theorem physical_pairs (q : 0 < g) (r : 0 < R) (v : Candidate g k G)
    (d : TrueLimit g k G) {D : ℕ} (w : Result (box G R) D) :
    ∃ μ : ℝ, 0 < μ ∧ PhysicalPairs g k R μ := by
  obtain ⟨S⟩ := candidate_spectrum v q r
  have h : FixedPairs g k G R S :=
    fun _ a e _ _ h l => fixed (any_profile v d a e) a e q r h l S
  obtain ⟨μ,m,b⟩ := countable_result w
  exact ⟨μ,m,combine r h b⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
