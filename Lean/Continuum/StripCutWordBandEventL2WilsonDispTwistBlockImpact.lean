import StripCutWordBandEventL2WilsonDispTwistBlockRoute
/-! A lower bound on the response forces a large signed two-sided defect for a very small bend. -/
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
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Block
variable {k : ℤ}

open Conditional
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}
variable {o : Fin 2} {x : Plane.Base (dim 1 A A)} {u : ℝ}

def Impact (β : ℝ) (k : ℤ) (A m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2)
    (d n : ℕ) (u C : ℝ) :=
  ∃ V : SU, (n:ℝ)*(d:ℝ)^2*(1-halfTrace V) ≤ C ∧
    u ≤ variation β k (rail A m l x o) d (loopAt A m l x o d) n V

theorem impact (p : 0 < u) :
    ∃ C > 0, ∃ b : ℝ, ∀ n : ℕ, b ≤ √(n:ℝ) →
    ∀ (β : ℝ), 0 ≤ β → ∀ (k : ℤ) (A m l j : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2),
      2^j < A → u ≤ response ((law β k A A m l).map (stripLoop x o (2^j))) n →
      Impact β k A m l x o (2^j) n u C := by
  obtain ⟨C,a,b,y⟩ := quiet p
  refine ⟨2*C,by positivity,b,?_⟩
  intro n z β g k A m l j x o q h
  letI := law_probability g k A A m l
  have c := based_cont x o (2^j)
  let μ := (law β k A A m l).map (basedStrip x o (2^j))
  obtain ⟨Q,w,e,t⟩ := y n z μ (Measure.isProbabilityMeasure_map c.measurable.aemeasurable)
  obtain ⟨V,f,r⟩ := tiny_root w j a e
  obtain ⟨s,v⟩ := route m l x o q
  refine ⟨V,r,?_⟩
  rw [variation_eq β k s (loopAt_cont _ _ _ _ _ _) v n V,f,loopAt,
    ← rotated_value g k m l c,← rotated_value g k m l c,← rotated_value g k m l c]
  rw [based_mean] at h
  dsimp only [μ] at t
  linarith only [t,h]

end Block

end Twist

end Dispersion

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
