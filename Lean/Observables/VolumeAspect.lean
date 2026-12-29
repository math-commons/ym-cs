import VolumeCompact

/-!
# A sufficient aspect ratio test with exponent independent of rank at fixed scalar rate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)


variable {E : ℝ} {α : Type} {φ : Filter α} {D₃ : α → Period}
open Variation (factor deviation)

open Corner.Clover (recordAt Growing Batch)
variable {G₁ : α → Mesh 1} {Z₁ : α → Fin m → Axis → ℤ}

open Torus.ObservationGrid (cell)
variable {V₁ W₁ : ℝ}

variable {X Y Z : ℝ}

variable {ξ : Locations m} {U : Set (Locations m)} {Y₀ : α → Locations m}

open Corner.Clover (minSide maxSide Moderate)

lemma side_bounds (L : Period) (j : Axis) : minSide L ≤ L j ∧ L j ≤ maxSide L := by
  fin_cases j <;> simp [minSide,maxSide]

lemma aspect_squared (p : 0 < minSide L) :
    relativeVolume L (minSide L) ≤ (maxSide L / minSide L)^2 := by
  have x := p.trans_le (side_bounds L 0).1
  have y := p.trans_le (side_bounds L 1).1
  have z := p.trans_le (side_bounds L 2).1
  have a := (side_bounds L 0).2
  have b := (side_bounds L 1).2
  have c := (side_bounds L 2).2
  have t : 0 < maxSide L := x.trans_le a
  have u : L 2*L 0*L 1 ≤ maxSide L*maxSide L*minSide L := by
    unfold minSide
    rcases min_choice (L 0) (min (L 1) (L 2)) with e|e
    · rw [e,mul_right_comm (L 2)]
      gcongr
    rw [e]
    rcases min_choice (L 1) (L 2) with f|f
    · rw [f]
      gcongr
    rw [f,mul_comm (L 2),mul_right_comm (L 0)]
    gcongr
  unfold relativeVolume Variation.factor
  rw [div_le_iff₀ (by positivity),
    show (maxSide L/minSide L)^2*minSide L^3=maxSide L*maxSide L*minSide L by
      field_simp]
  exact u

theorem volume_of_aspect (c : Moderate φ D₃ (μ/4)) : VolumeSchedule φ D₃ μ := by
  have h := (Corner.Clover.extremes_grow c.1).1
  refine ⟨_,h,.of_forall (fun _ j => (side_bounds _ j).1),?_⟩
  have u := c.2.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at u
  have t := h.eventually (eventually_gt_atTop 0)
  refine squeeze_zero' (t.mono fun i p => mul_nonneg
    (zero_le_one.trans (relative_ge p (fun j => (side_bounds _ j).1))) (exp_pos _).le) ?_ u
  filter_upwards [t] with i p
  rw [mul_pow,← exp_nat_mul,show ((2:ℕ):ℝ)*(-(μ/4*minSide (D₃ i))) =
    -(μ/2)*minSide (D₃ i) by push_cast;ring]
  exact mul_le_mul_of_nonneg_right (aspect_squared p) (exp_pos _).le

#print axioms side_bounds
#print axioms aspect_squared
#print axioms volume_of_aspect

end YMCS.Marked.InfiniteBox
