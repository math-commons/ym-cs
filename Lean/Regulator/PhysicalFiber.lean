import WhiteningJacobian
import StandardWindow
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

open Window

def stationaryFactor (ν : Measure Colour.Triple)
    (W : Form (Slice.bare l M τ A V U)) (t r : ℝ) :=
  Angular.factor ν ^ Fintype.card (Free l M) *
    (t^(3*Fintype.card (Free l M)) * (Real.sqrt (LinearMap.det W.op))⁻¹) *
    Conditioned.Z ν r ^ Fintype.card (Free l M)

theorem stationary_pos (p : 0 < t) (d : 0 < r) : 0 < stationaryFactor ν W t r := by
  unfold stationaryFactor
  have a := factor_pos ν
  have b := determinant_pos W
  have c := mass ν d
  positivity

def safe (W : Form (Slice.bare l M τ A V U)) (t r : ℝ) :=
  ∀ X ∈ balls l M r, ∀ i, ‖offset W t X i‖ ≤ 1

def displaced (W : Form (Slice.bare l M τ A V U)) (t : ℝ) (X : Modes l M) :=
  displace l M U (offset W t X).ofLp

structure Identifies (D : Window l M) (W : Form (Slice.bare l M τ A V U)) (t r : ℝ) : Prop where
  tree : OnTree l M U
  small : safe W t r
  same : D.fiber V = expAt (fun i : Free l M => U i.val) '' (whiten W t '' balls l M r)

theorem identify {Q : Set (Field M)} {R : Sweep l M} (C : Chart Q r R)
    (hV : V ∈ Q) (a : OnTree l M U) (b : safe W t r)
    (e : ∀ X ∈ balls l M r, R V X = displaced W t X) :
    Identifies C.window W t r := by
  refine ⟨a,b,?_⟩
  rw [C.exact_fiber hV,Set.image_image]
  apply Set.image_congr
  intro X h
  funext i
  rw [Chart.links,e X h,displaced,displace,dif_neg i.property]
  rfl

namespace Identifies
variable {D : Window l M} {W : Form (Slice.bare l M τ A V U)} (j : Identifies D W t r)
include j

lemma restore_eq (X : Modes l M) :
    restore l M (expAt (fun i : Free l M => U i.val) (whiten W t X)) =
      displaced W t X := by
  have b : OnTree l M (displaced W t X) := raw_tree j.tree _
  have e : expAt (fun i : Free l M => U i.val) (whiten W t X) =
      takeFree l M (displaced W t X) := by
    funext i
    rw [takeFree,fixes b,displaced,displace,dif_neg i.property]
    rfl
  rw [e,restored,fixes b]

theorem integral (p : 0 < t) (d : 0 < r) {F : Field (fine l M) → ℂ}
    (h : Admitted F) (s : ℝ) :
    D.cut.applyK s F V = stationaryFactor ν W t r •
      ∫ X, restoreGaussian X •
        (haarSin (offset W t X) • (kernel l M s (displaced W t X) V • F (displaced W t X)))
        ∂Conditioned.product ν r := by
  have c : Set.MapsTo (whiten W t) (balls l M r) (rectangle (Free l M)) := by
    intro X hx i _
    rw [zone,Metric.mem_closedBall,dist_zero_right]
    exact j.small X hx i
  have m : Measurable (fun z => kernel l M s (restore l M z) V • F (restore l M z)) :=
    ((meas_kernel l M s).comp ((measurable_restore l M).prodMk measurable_const)).smul
      (h.meas.comp (measurable_restore _ _))
  rw [D.section_eq h,j.same,linear_change ν _ _ (whiten_inj W p) (compact_balls _ _ _) c m,
    whiten_det W p,remove_gaussian ν d,stationaryFactor]
  simp only [j.restore_eq,mul_smul]
  rfl

end Identifies

end
end YMCS.Torus.Vacuum.Comparison
