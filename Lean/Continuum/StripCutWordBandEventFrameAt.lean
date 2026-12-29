import StripCutWordBandEventTVResult
import ExactBlocking
/-! An exact spacetime change of gauge supported on a single selected slice. All other spatial slices are fixed. -/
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

def turnAt (e : (N 2).val = n+1) (t : Fin (n+1)) (g : Line N) : Frames N :=
  fun a => if ((point e).symm a).2 = t then g ((point e).symm a).1 else 1

def spin (N : Shape) (g : Line N) (x : Links N) := Bridge.rotate src dst g x

lemma hit_slice (e : (N 2).val = n+1) (t : Fin (n+1)) (g : Line N) (U : Field N) :
    Plane.links e (Torus.rotate (turnAt e t g) U) t = spin N g (Plane.links e U t) := by
  change Plane.links e (Rectangle.changeField (turnAt e t g) U) t = _
  rw [Rectangle.links_change]
  simp [turnAt,spin]

lemma miss_slice (e : (N 2).val = n+1) {t j : Fin (n+1)}
    (h : j ≠ t) (g : Line N) (U : Field N) :
    Plane.links e (Torus.rotate (turnAt e t g) U) j = Plane.links e U j := by
  change Plane.links e (Rectangle.changeField (turnAt e t g) U) j = _
  rw [Rectangle.links_change]
  funext a
  simp [Bridge.rotate,turnAt,h]

lemma spin_cont (N : Shape) :
    Continuous (fun a : Line N × Links N => spin N a.1 a.2) :=
  Bridge.rotate_continuous _ _

def moved (N : Shape) (g : Line N) (f : Mask (Links N)) : Mask (Links N) :=
  f.pull (p:=spin N g) ((spin_cont N).comp (continuous_const.prodMk continuous_id)).measurable

lemma spin_mul (g h : Line N) (x : Links N) :
    spin N (g*h) x = spin N g (spin N h x) := Bridge.rotate_mul _ _ _ _ _

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
