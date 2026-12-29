import StripCutWordBandEventL2Jensen
import StripCutWordBandEventL2Partition
/-! For one slice, optimization over finite gauge-invariant histograms recovers exactly the full information. There is no loss from averaging before quantization. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

def Invariant (N : Shape) (proj : Links N → Y) :=
  ∀ g : Line N, ∀ x, proj (spin N g x) = proj x

def GaugeBins (N : Shape) (ρ : Measure (Links N)) (ν : SignedMeasure (Links N)) (c : ℝ) :=
  ∀ n, ∀ proj : Links N → Fin (n+2), Measurable proj → Invariant N proj →
    histogram ρ ν proj ≤ c

theorem gauge (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) (h : 0 ≤ c) :
    let ρ := baseLaw β k A B m s r
    let ν := change β k u m s r
    GaugeBins (dim 1 A B) ρ ν c ↔ value ρ ν ≤ c := by
  intro ρ ν
  have e : Valid ρ ν := (finite p k u m r z).1
  refine ⟨?_,fun t n proj a _ => (e.partition h).mpr t n proj a⟩
  intro t
  apply (e.iff h).mp
  intro f
  let l := averaged (dim 1 A B) f
  have q := e.from_codes l fun n => t n _ (code_meas l n) fun g x =>
    congrArg (cellIndex n) (averaged_fixed (dim 1 A B) f g x)
  have x : spread ρ l.f ≤ spread ρ f.f := by
    have y := average_var p k m (2*(2*r)*s+(4*s-1)) f
    rwa [var_eq p,var_eq p] at y
  have b (d : SliceTest A B) : slopeAt β k u (m+2*r*s) s r (single A B d) =
      score ρ (ν.rnDeriv ρ) d.f := reads p k u _ m r z
  have y : score ρ (ν.rnDeriv ρ) l.f = score ρ (ν.rnDeriv ρ) f.f := by
    rw [← b,← b,← put,← put]
    exact slope_average p k _ _ _ _ _ _ _
  rw [← y]
  exact q.trans (mul_le_mul_of_nonneg_right x h)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
