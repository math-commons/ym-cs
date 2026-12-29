import StripCutWordBandEventL2WilsonDispTwistCondPadding
/-! The common one-slice law has separation four on the same mesh as both limiting entries. -/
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

def finiteRead (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i j a t : ℕ) :=
  measurements g k (fun b => Reconstruct.window (withUnit V) (i+1) b (φ a))
    (ψ t) (leftTime α R (L (φ a)) (ψ t)) (rightTime α R (ψ t)) (i+1) j

theorem same_time (w : Scales α R g L ψ φ)
    (d : Unified g k (withUnit V) heights 0 ψ φ C₀ A₀) (i j : ℕ) (h : j ≤ i+1) :
    Nested (finiteRead g k V ψ φ i j) (A₀.data 4 (i+1) j) := by
  obtain ⟨_,y,v,_⟩ := d.windows (i+1)
  rw [d.entry (i+1) _ _ le_rfl h 4 (by norm_num)]
  refine ⟨_,v.outer 4 (by norm_num) (i+1) j,?_⟩
  have l := w.vol
  filter_upwards [(l.comp d.volume.tendsto_atTop).eventually (eventually_gt_atTop 4)] with a e
  have b : 4 < L (φ a) - 2*Reconstruct.height heights (i+1) := by simpa [height_null] using e
  have m : Tendsto (fun t => duration α R t (leftTime α R (L (φ a)) t)) atTop
      (𝓝 (L (φ a)-2*Reconstruct.height heights (i+1)-4)) := by
    rw [height_null]
    change 4 < L (φ a) at e
    have u := (fits (r:=0) w.pos w.mesh w.length (t:=L (φ a)-2*0-4)
      (by simp; linarith)).2
    rw [Nat.cast_zero,sub_zero] at u
    exact u
  have n : Tendsto (fun t => duration α R t (rightTime α R t)) atTop (𝓝 4) := by
    have t := arctime w.pos w.mesh w.length one_pos 3
    norm_num at t
    refine t.congr' (.of_forall fun s => ?_)
    congr 1
    have := positive_ticks α R 1 s
    unfold rightTime arcSlots
    omega
  exact (y (φ a)).read 4 (by norm_num) b _ _ m n (i+1) j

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
