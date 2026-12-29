import StripCutWordBandEventL2WilsonDispTwistHaar
/-! An ordered product along a simple directed path has a prefix independent of the next link. -/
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
variable {p : ℕ → I} {V : SU}

def along (p : ℕ → I) (U : I → SU) : ℕ → SU
  | 0 => 1
  | m+1 => along p U m * U (p m)

def Simple (p : ℕ → I) (m : ℕ) := Set.InjOn p (↑(Finset.range m))

lemma Simple.cut (h : Simple p m) (e : n ≤ m) : Simple p n :=
  Set.InjOn.mono (Finset.range_mono e) h

lemma Simple.fresh (h : Simple p (m+1)) {j : ℕ} (e : j < m) : p j ≠ p m := by
  intro q
  exact e.ne (h (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) q)

lemma along_eq {U W : I → SU} (e : ∀ j < m, U (p j) = W (p j)) :
    along p U m = along p W m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [along,along,ih (fun j h => e j (by omega)),e m (by omega)]

lemma along_cont (p : ℕ → I) (m : ℕ) : Continuous (fun U => along p U m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact ih.mul (continuous_apply _)

def turn (p : ℕ → I) (V : SU) (m : ℕ) (U : I → SU) :=
  (along p U m)⁻¹ * V * along p U m

lemma turn_cont (p : ℕ → I) (V : SU) (m : ℕ) : Continuous (turn p V m) :=
  ((along_cont p m).inv.mul continuous_const).mul (along_cont p m)

lemma turn_free [DecidableEq I] (h : Simple p (m+1)) (V : SU) :
    Avoids (turn p V m) (p m) := by
  intro U v
  have e : along p (update U (p m) v) m = along p U m :=
    along_eq fun j l => update_of_ne (h.fresh l) _ _
  rw [turn,turn,e]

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
