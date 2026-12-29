import StripCutWordBandEventTwirl
import StripCutWordBandEventRounding
/-! The maximizer may always be chosen as an invariant event, with no assumptions on the first word or the remaining slots. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

lemma fixed_extremum {L : Mask (Links N) → ℝ} {ν : SignedMeasure (Links N)}
    (p : Represents L ν) (y : ∀ f, L (averaged N f) = L f)
    {g : Mask (Links N)} (u : ∀ f, |L f| ≤ |L g|) :
    ∃ b, Observable N b ∧ L b = L g := by
  have z : ∀ f, |L f| ≤ |L (averaged N g)| := fun f => by rw [y]; exact u f
  obtain ⟨b,h,v⟩ := extremal_flag (averaged_fixed N g) p.mid z
  exact ⟨b,h,v.trans (y g)⟩

theorem slot_best (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (m s r : ℕ) (i : Fin (d+1)) :
    ∃ b, Observable (dim 1 A B) b ∧ ∀ f,
      |slopeAt β k u m s r (Function.update v i f)| ≤
      |slopeAt β k u m s r (Function.update v i b)| := by
  have y := marginal_represents p k u v m s r i
  obtain ⟨f,_,z⟩ := y.best
  obtain ⟨b,h,e⟩ := fixed_extremum (N:=dim 1 A B) y (slope_average p k u v m s r i) z
  exact ⟨b,h,fun g => (z g).trans_eq (congrArg abs e.symm)⟩

def InvariantEvents (v : Word A B d) := ∀ i, Observable (dim 1 A B) (v i)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
