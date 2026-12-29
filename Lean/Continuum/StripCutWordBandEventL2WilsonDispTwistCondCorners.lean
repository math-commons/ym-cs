import StripCutWordBandEventL2WilsonDispTwistCondUnitTime
/-! Read the diagonal and the mixed matrix element against the empty probe in the same finite window. -/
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
namespace Conditional
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {C₀ : ℕ → Law}

lemma at_zero {A B d : ℕ} (h : d = 0) (β : ℝ) (k : ℤ) (u v : Word A B d) (m n : ℕ) :
    entryWord β k u v m n =
      entryWord β k (single A B (u 0)) (single A B (v 0)) m n := by
  subst d
  rw [single_word,single_word]

theorem corners (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i a t : ℕ) :
    let m := leftTime α R (L (φ a)) (ψ t)
    let n := rightTime α R (ψ t)
    let β := Torus.beta g (α (ψ t))
    let f := V i (φ a) (ψ t) 0
    finiteRead g k V ψ φ i (i+1) a t = entryWord β k (single _ _ f) (single _ _ f) m n ∧
    (finiteRead g k V ψ φ i 0 a t).re = marked β k f m n := by
  intro m n β f
  have h := congrFun (depth_null (i+1)) (ψ t)
  unfold finiteRead measurements Words.table
  rw [at_zero h,at_zero h]
  simp only [extreme,first_slot]
  exact ⟨rfl,rfl⟩

end Conditional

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
