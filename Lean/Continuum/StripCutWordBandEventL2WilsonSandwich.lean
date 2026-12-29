import StripCutWordBandEventL2WilsonPaths
/-! At every admissible cutoff the square of every detour response is controlled by a first-degree trace test and by the total information. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}

theorem first_square (e : Valid μ₀ ν₀) (L : C(Links N,SU)) :
    let j := score μ₀ (ν₀.rnDeriv μ₀) (ramp L).f
    4*j^2 ≤ table (traceTest L) μ₀ ν₀ {1} (fun _ => 2*j) := by
  intro j
  simp only [table,quadraticForm,sum_singleton,first_trace e]
  change 4*j^2 ≤ 2*(2*j*(2*j))-2*j*(2*j)*gram (traceTest L) μ₀ 1 1
  linarith only [mul_le_mul_of_nonneg_left (first_gram e L) (sq_nonneg j)]

open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def pathTable (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r a t : ℕ) (s : Detours α R L Z ψ φ i a t) :=
  testAt g k (ribbon α R L P Q Z) ψ φ i r a t (traceTest (pathAt α R L P Q Z ψ φ i a t s))

theorem sandwich (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ s,
    let j := pathSlope g k α R L P Q Z ψ φ i r a t s
    let T := pathTable g k α R L P Q Z ψ φ i r a t s
    4*j^2 ≤ T {1} (fun _ => 2*j) ∧
      ∀ F d, T F d ≤ powerAt g k (ribbon α R L P Q Z) ψ φ i r a t := by
  let U := ribbon α R L P Q Z
  filter_upwards [test_at w k U i r,slope_eq w k U i r,live w k U i r] with a u v y
  filter_upwards [u,v,y] with t h b e
  intro s
  dsimp only [U] at h b
  simp only [pathTable,pathSlope,h,b]
  exact ⟨first_square e.1 _,fun F d => table_le e.1 F d⟩

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
