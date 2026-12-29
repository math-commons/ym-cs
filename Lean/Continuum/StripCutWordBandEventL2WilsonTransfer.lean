import StripCutWordBandEventL2WilsonGram
/-! Read bounded continuous moments through masks, then transfer the entire moment table through an arbitrary continuous observation. -/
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
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

def radius (f : C(X,ℝ)) := ‖f‖ + 1

omit [MeasurableSpace X] [BorelSpace X] in
lemma radius_pos (f : C(X,ℝ)) : 0 < radius f := by unfold radius; positivity

omit [MeasurableSpace X] [BorelSpace X] in
lemma radius_bound (f : C(X,ℝ)) (x : X) : |f x| ≤ radius f := by
  rw [← Real.norm_eq_abs]
  exact (f.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)

def readMask (f : C(X,ℝ)) : Mask X :=
  scaleMask f.continuous.measurable (radius_pos f) (radius_bound f)

lemma restore (f : C(X,ℝ)) (x : X) :
    2 * radius f * (readMask f).f x + (-radius f) = f x := by
  have p := radius_pos f
  dsimp only [readMask,scaleMask]
  rw [mul_div_cancel₀ _ (by positivity : 2*radius f ≠ 0)]
  ring

lemma score_mask (e : Valid ρ ν) (f : C(X,ℝ)) :
    score ρ (ν.rnDeriv ρ) f = 2 * radius f * score ρ (ν.rnDeriv ρ) (readMask f).f := by
  rw [← affine_score (SignedMeasure.integrable_rnDeriv ν ρ) e.zero _ _ (-radius f)]
  simp_rw [restore]

variable [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] {ι : Type}

omit [CompactSpace X] in
lemma moment_pull (e : Valid ρ ν) (q : C(X,Y)) (f : C(Y,ℝ)) :
    score (ρ.map q) (SignedMeasure.rnDeriv (ν.map q) (ρ.map q)) f =
      score ρ (ν.rnDeriv ρ) (f.comp q) := by
  have m := q.continuous.measurable
  rw [score_mask (e.project m).1,e.transfer m,
    ← affine_score (SignedMeasure.integrable_rnDeriv ν ρ) e.zero _ _ (-radius f)]
  simp only [Mask.pull,restore]
  rfl

omit [CompactSpace X] in
theorem table_pull (e : Valid ρ ν) (q : C(X,Y)) (b : ι → C(Y,ℝ)) (F : Finset ι) (d : ι → ℝ) :
    table b (ρ.map q) (ν.map q) F d = table (fun i => (b i).comp q) ρ ν F d := by
  have m : moment b (ρ.map q) (ν.map q) = moment (fun i => (b i).comp q) ρ ν :=
    funext fun i => moment_pull e q (b i)
  have h : gram b (ρ.map q) = gram (fun i => (b i).comp q) ρ := by
    funext i j
    exact integral_map q.continuous.measurable.aemeasurable
      ((b i).continuous.mul (b j).continuous).aestronglyMeasurable
  rw [table,m,h,table]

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
