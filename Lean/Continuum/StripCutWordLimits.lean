import StripCutWordEncode
/-! All ordered word pairs converge at once, for every pair of strictly positive free arcs and every complex combination. -/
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
namespace Words
open Mixed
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

variable {T : Tower α w g k R x y} {d : ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

variable {U : ℕ → Probes α R x y d}

def pairValue (X : ℕ → ℝ) (Q : ℕ → MatrixEntries) (k : ℤ) (μ h t b : ℝ)
    (D : Finset ℕ) (z : ℕ → ℂ) :=
  ∑' j, pairTerms (mix D (orient k ∘ z) Q) X μ h t b j

def WordLimits (g : ℝ) (k : ℤ) (U : ℕ → Probes α R x y d) (φ : ℕ → ℕ) (h : ℝ)
    (X : ℕ → ℝ) (Q : ℕ → MatrixEntries) :=
  ∀ (t b μ : ℝ), 0 < t → 0 < b → b < t-2*h → ∀ M₁ M₂ : ℕ → ℕ,
    Tendsto (fun i => duration α R (φ i) (M₁ i)) atTop (𝓝 (t-2*h-b)) →
    Tendsto (fun i => duration α R (φ i) (M₂ i)) atTop (𝓝 b) →
    let Z := recover (pairValue X Q k μ h t b)
    (∀ j l, Tendsto (fun i => measurements g k U (φ i) (M₁ i) (M₂ i) j l) atTop (𝓝 (Z j l))) ∧
    positive Z ∧ ∀ D z, form D z Z = (pairValue X Q k μ h t b D z : ℂ)

theorem word_limits (s : StrictMono φ) (a : Admits T) (p : ∀ i, 0 < α i)
    (e : Tendsto (fun i => duration α R i (d i)) atTop (𝓝 h)) (q : 0 < g) (r : 0 < R)
    (d₀ : ∀ i m n D z, form D z (provisional T U i m n) =
      (normalized (T.list i) (mix D (orient k ∘ z) (fun l => P l i))
        (period α R d i m n) (duration α R i m) (duration α R i n) : ℂ))
    (f : ∀ D z, Matches (T.list ∘ φ) (fun i => mix D z (fun l => P l (φ i))) X (mix D z Q)) :
    WordLimits g k U φ h X Q := by
  intro t b μ t₀ h₀ u M₁ M₂ l v
  have w := period_limit s e l v
  let A := fun i => provisional T U (φ i) (M₁ i) (M₂ i)
  have y (D : Finset ℕ) (z : ℕ → ℂ) :
      Tendsto (fun i => form D z (A i)) atTop (𝓝 (pairValue X Q k μ h t b D z : ℂ)) := by
    have m := (f D (orient k ∘ z) t h b μ t₀ h₀ (sub_pos.mpr u) _ _ _ l v w).2
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp m).congr'
      (.of_forall fun i => (d₀ _ _ _ _ _).symm)
  obtain ⟨c,j⟩ := recover_forms y
  have z := fun i l => (c i l).congr_dist (a.error p q r U s w i l)
  refine ⟨z,positive.closed (.of_forall fun i => ?_) z,j⟩
  have m : 0 ≤ beta g (α (φ i)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact table_pos m k (fun j => U j (φ i)) _ _


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
