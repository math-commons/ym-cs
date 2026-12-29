import StripCutMixSelect
import StripCutMixEncode
/-! Common entry limits for the untruncated signed law, with simultaneous spectral formulas for all finite complex combinations. -/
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
namespace Mixed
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

variable {T : Tower α w g k R x y} {U : ℕ → Tests α R x y}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

def Limits (g : ℝ) (k : ℤ) (U : ℕ → Tests α R x y) (φ : ℕ → ℕ)
    (X : ℕ → ℝ) (Q : ℕ → MatrixEntries) :=
  ∀ (t b μ : ℝ), 0 < b → b < t → ∀ M₁ M₂ : ℕ → ℕ,
    Tendsto (fun i => duration α R (φ i) (M₁ i)) atTop (𝓝 (t-b)) →
    Tendsto (fun i => duration α R (φ i) (M₂ i)) atTop (𝓝 b) →
    let Z := recover (value X Q k μ t b)
    (∀ j l, Tendsto (fun i => dataTable g k U (φ i) (M₁ i) (M₂ i) j l) atTop (𝓝 (Z j l))) ∧
    positive Z ∧ ∀ D z, form D z Z = (value X Q k μ t b D z : ℂ)

theorem limits (s : StrictMono φ) (a : Admissible T) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R)
    (d : ∀ i m n D z, form D z (draft T U i m n) =
      (normalized (T.list i) (mix D (orient k ∘ z) (fun l => P l i))
        (circumference α R i m n) (duration α R i m) (duration α R i n) : ℂ))
    (f : ∀ D z, Matches (T.list ∘ φ) (fun i => mix D z (fun l => P l (φ i))) X (mix D z Q)) :
    Limits g k U φ X Q := by
  intro t b μ h u M₁ M₂ l v
  have w := circle_limit e s l v
  rw [sub_add_cancel] at w
  let A := fun i => draft T U (φ i) (M₁ i) (M₂ i)
  have y (D : Finset ℕ) (z : ℕ → ℂ) :
      Tendsto (fun i => form D z (A i)) atTop (𝓝 (value X Q k μ t b D z : ℂ)) := by
    have m := (f D (orient k ∘ z) t 0 b μ (h.trans u) h (by linarith) _ _ _
      (by simpa only [mul_zero,sub_zero] using l) v w).2
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp m).congr'
      (.of_forall fun i => (d _ _ _ _ _).symm)
  obtain ⟨c,j⟩ := recover_forms y
  have z := fun i l => (c i l).congr_dist (a.error p q r U s w i l)
  refine ⟨z,positive.closed (.of_forall fun i => ?_) z,j⟩
  have m : 0 ≤ beta g (α (φ i)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact exact_positive m k (fun j => U j (φ i)) _ _

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
