import StripCutSequences
/-! Choose positive empty runs by rounding the two arcs separately. The extra time for the occupied slices vanishes in the limit. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

variable {T : Tower α w g k R x y} {U : Tests α R x y} {P : ℕ → MatrixEntries}
    {Q : MatrixEntries} {M₁ M₂ : ℕ → ℕ}

def sampledPair (g : ℝ) (k : ℤ) (U : Tests α R x y) (t b : ℝ) (i : ℕ) :=
  observe g k U i (ticksAt α R (t-b) i - 1) (ticksAt α R b i - 1)

lemma arc (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0))
    (r : 0 < R) (s : StrictMono φ) (l : 0 < b) :
    Tendsto (fun i => duration α R (φ i) (ticksAt α R b (φ i)-1)) atTop (𝓝 b) := by
  simp only [duration,Nat.sub_add_cancel (positive_ticks α R b _)]
  exact (reading_limit p e r l).comp s.tendsto_atTop

theorem PairLimits.sample (d : PairLimits g k U φ X Q) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R) (s : StrictMono φ)
    (μ : ℝ) (l : 0 < b) (h : b < t) :
    Tendsto (sampledPair g k U t b ∘ φ) atTop (𝓝 ((∑' j, pairTerms Q X μ 0 t b j : ℝ) : ℂ)) :=
  d t b μ l h _ _ (arc p e r s (sub_pos.mpr h)) (arc p e r s l)

abbrev FamilyTests (α : ℕ → ℝ) (R : ℝ) (L : ℕ → ℝ) :=
  ℕ → ∀ i, Tests α R (L i) (L i)

variable {L : ℕ → ℝ} {S : Spectrum (box G R)}

theorem fixed_list (d : FixedPairs g k G R S) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R) (a : ∀ i, 0 < L i)
    (U : FamilyTests α R L) :
    ∃ (ψ : ℕ → ℕ → ℕ) (P : ℕ → ℕ → MatrixEntries), (∀ i, StrictMono (ψ i)) ∧
      (∀ j, UniformColumns (P j)) ∧
      ∀ j i (μ b : ℝ), 0 < b → b < L i →
        Tendsto (sampledPair g k (U j i) (L i) b ∘ ψ i) atTop
          (𝓝 ((corr S L (P j) μ 0 i b : ℝ) : ℂ)) := by
  choose ψ Q s m using fun i => d α p e (L i) (L i) (a i) (a i) (fun j => U j i)
  refine ⟨ψ,fun j i => Q i j,s,fun j => ⟨1,.of_forall fun i => (m i j).1⟩,?_⟩
  exact fun j i μ _ h l => (m i j).2.sample p e r (s i) μ h l

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
