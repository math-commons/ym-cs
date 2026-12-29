import BellClosed
import Mathlib.MeasureTheory.Measure.Hausdorff
/-!
# Only a prescribed fraction of the coupling interval can escape the chord bound
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

theorem good_mass (u : Band N β) (p : Prices 1 D) (k : ℤ) (e : 0 < w) :
    ENNReal.ofReal (1-w) ≤ MeasureTheory.volume (goodSet N k β D w) := by
  have l := (contract u p e k).hausdorffMeasure_image_le (zero_le_one : (0:ℝ) ≤ 1)
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at l
  have t : MeasureTheory.volume (interiorBand w) ≤ MeasureTheory.volume (goodSet N k β D w) :=
    (measure_mono (cover u p e k)).trans (by simpa using l)
  rwa [interiorBand,Real.volume_Icc,show 2-w/2-(1+w/2) = 1-w by ring] at t

theorem bad_mass (u : Band N β) (p : Prices 1 D) (k : ℤ) (e : 0 < w) (a : w ≤ 1) :
    MeasureTheory.volume (Set.Icc (1:ℝ) 2 \ goodSet N k β D w) ≤ ENNReal.ofReal w := by
  have l := good_compact u k D w
  rw [measure_sdiff (good_subset _ _ _ _ _) l.measurableSet.nullMeasurableSet l.measure_lt_top.ne,
    Real.volume_Icc,tsub_le_iff_right]
  refine le_trans ?_ (add_le_add le_rfl (good_mass u p k e))
  rw [← ENNReal.ofReal_add e.le (sub_nonneg.mpr a)]
  norm_num

#print axioms good_mass
#print axioms bad_mass
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
