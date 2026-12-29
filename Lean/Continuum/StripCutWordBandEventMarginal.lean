import StripCutWordBandEventReal
import StripCutWordBandEventSlot
/-! The marginal on one chosen spatial slot of the comparison word, with every other slot and the original word fixed. -/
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

abbrev SliceSpace (A B : ℕ) := Links (dim 1 A B)

def onSlot (u v : Word A B d) (i : Fin (d+1)) (m n : ℕ) (β : ℝ) (k : ℤ) :
    SignedMeasure (SliceSpace A B) :=
  pushed (prior (dim (size d (m+1) (n+1)) A B))
    (coordinate ((height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)) i)
    (realWeight β k (wordMask u (Function.update v i .empty) m n))

theorem slot_represents (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (i : Fin (d+1)) (m n : ℕ) :
    Represents (fun f => (entryWord β k u (Function.update v i f) m n).re)
      (onSlot u v i m n β k) := by
  let e := (height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)
  exact real_functional p k (fun f => wordMask u (Function.update v i f) m n)
    (coordinate e i) (coordinate_meas e i) (slot e u v i)

def marginal (β : ℝ) (k : ℤ) (u v : Word A B d) (m s r : ℕ) (i : Fin (d+1)) :
    SignedMeasure (SliceSpace A B) :=
  let ν := fun t => onSlot u v i (m+(4*s-1-t)) (2*r*s+t) β k
  (s:ℝ) • (ν (2*s-1)-ν (2*s))

def slopeAt (β : ℝ) (k : ℤ) (u : Word A B d) (m s r : ℕ) (v : Word A B d) :=
  speed s (compareAt β k u v m s r)

theorem marginal_represents (p : 0 ≤ β) (k : ℤ) (u v : Word A B d)
    (m s r : ℕ) (i : Fin (d+1)) :
    Represents (fun f => slopeAt β k u m s r (Function.update v i f))
      (marginal β k u v m s r i) :=
  (slot_represents p k u v i _ _).difference (slot_represents p k u v i _ _) (Nat.cast_nonneg s)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
