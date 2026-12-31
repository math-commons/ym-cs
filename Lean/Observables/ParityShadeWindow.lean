import ParityCarryError
import JetShadeWindow
/-!
# Scaled bounds with the actual imaginary components of transported fields
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


theorem scaled_band (ha : 0 ≤ a) (hg : 0 < g) (h : CloverRun m j hL P g)
    (e : tracked S r hL h) (c : h.Charts) :
    |scaled m j g hL - localSum h c a / distance L (fraction m)| ≤
      highPrice P g (distance L (fraction m)) + outsideCost r*a*(g/4) := by
  have hd := (geom m hL).distance_pos
  obtain ⟨t⟩ := e
  have est := t.band_error (run_pos m hL hg) ha c
  rw [initial_value m j hL hg] at est
  rw [show scaled m j g hL - localSum h c a / distance L (fraction m) =
    (distance L (fraction m) * scaled m j g hL - localSum h c a) /
      distance L (fraction m) by rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact est.trans_eq (by unfold running highPrice; ring)

theorem scaled_envelope (hg : 0 < g) (h : CloverRun m j hL P g)
    (e : tracked S r hL h) :
    |scaled m j g hL| ≤ allCost r*(g/4) + P.rough*(g/4)^3*(distance L (fraction m))^2 := by
  obtain ⟨t⟩ := e
  have est := t.sample (run_pos m hL hg)
  have hd := (geom m hL).distance_pos
  rw [initial_value m j hL hg,abs_mul,abs_of_pos hd] at est
  exact le_of_mul_le_mul_left (est.trans_eq (by unfold running; ring)) hd

def radius (l : ℕ+) (b : ℕ) := ((l.val:ℝ)^b)⁻¹

lemma radius_pos (l : ℕ+) (b : ℕ) : 0 < radius l b := by unfold radius; positivity

lemma radius_zero (hl : 2 ≤ l.val) : Tendsto (radius l) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by
    exact_mod_cast (show 1 < l.val by omega)))

#print axioms scaled_band
#print axioms scaled_envelope
end YMCS.Torus.ParityClover.Grid
end
