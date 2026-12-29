import StripCutWordBandEventL2Histogram
import Mathlib.MeasureTheory.Function.Floor
/-! Uniform quantization of any measurable unit mask by a finite statistic with an explicit reconstruction map. -/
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

def cellIndex (n : ℕ) (t : ℝ) : Fin (n+2) :=
  ⟨min ⌊((n:ℝ)+1)*t⌋₊ (n+1),by omega⟩

def code (f : Mask X) (n : ℕ) (x : X) := cellIndex n (f.f x)

lemma code_meas (f : Mask X) (n : ℕ) : Measurable (code f n) := by
  let v : ℕ → Fin (n+2) := fun i => ⟨min i (n+1),by omega⟩
  exact (measurable_of_countable v).comp (measurable_const.mul f.meas).nat_floor

def decode (n : ℕ) : Mask (Fin (n+2)) where
  f i := (i.val:ℝ)/((n:ℝ)+1)
  meas := measurable_of_countable _
  pos _ := by positivity
  hi i := (div_le_one (by positivity)).mpr (by
    exact_mod_cast (show i.val ≤ n+1 by omega))

def coarse (f : Mask X) (n : ℕ) := (decode n).pull (code_meas f n)

lemma round_error (f : Mask X) (n : ℕ) (x : X) :
    dist ((coarse f n).f x) (f.f x) ≤ 1/((n:ℝ)+1) := by
  have p : 0 < (n:ℝ)+1 := by positivity
  have a := Nat.floor_le (mul_nonneg p.le (f.pos x))
  have b := Nat.lt_floor_add_one (((n:ℝ)+1)*f.f x)
  have q : ⌊((n:ℝ)+1)*f.f x⌋₊ ≤ n+1 := by
    have y := a.trans (mul_le_of_le_one_right p.le (f.hi x))
    exact_mod_cast y
  dsimp only [coarse,Mask.pull,decode,code,cellIndex]
  rw [min_eq_left q,Real.dist_eq,abs_le]
  constructor <;> field_simp <;> linarith only [a,b]

theorem coarse_limit (f : Mask X) (x : X) :
    Tendsto (fun n => (coarse f n).f x) atTop (𝓝 (f.f x)) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => round_error f n x) tendsto_one_div_add_atTop_nhds_zero_nat)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
