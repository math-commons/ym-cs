import StripCutWordBandEventL2Finite
import StripCutWordBandEventTwirl
/-! Haar averaging cannot increase the actual one-slice variance. This uses the positive spatial marginal and the single-slot rotation identity. -/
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

lemma put (f : SliceTest A B) :
    Function.update (blank A B 0) 0 f = single A B f := by
  funext i
  rw [show i=0 by omega,Function.update_self]
  rfl

lemma average_one (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (f : SliceTest A B) :
    marked β k (averaged (dim 1 A B) f) m n = marked β k f m n := by
  rw [marked,marked,swap_real p k _ (blank _ _ _),swap_real p k (single A B f),
    ← put,← put,slot_average p]

lemma orbit_square (N : Shape) (f : Mask (Links N)) (x : Links N) :
    ((averaged N f).mul (averaged N f)).f x ≤ (averaged N (f.mul f)).f x := by
  let g := f.pull (p := fun u : Line N => spin N u x)
    (((spin_cont N).comp (continuous_id.prodMk continuous_const)).measurable)
  have e := sub_nonneg.mp (spread_nn (upright N) g)
  simpa only [averaged,Mask.mul,g,Mask.pull,sq] using e

theorem average_var (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (f : SliceTest A B) :
    variance β k (averaged (dim 1 A B) f) m n ≤ variance β k f m n := by
  letI := law_probability p k A B m n
  rw [variance,variance,average_one p k m n f]
  refine sub_le_sub ?_ le_rfl
  rw [← average_one p k m n (f.mul f),on_slice p,on_slice p]
  exact integral_mono (mask_int _ _) (mask_int _ _) (orbit_square _ f)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
