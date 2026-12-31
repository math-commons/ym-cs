import ParityProfileCompact
/-!
# A finite test on a limiting profile and the resulting continuum signal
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


namespace Profile
variable {S r hL} {hg : 0 < g}

variable {D : Run S r hL hg v P} {m₀ : ℕ → ℕ} {y : Array3}

lemma radius_limit (hl : 2 ≤ l.val) (K : ℝ) :
    Tendsto (bound l K) atTop (𝓝 0) := by
  have h := (radius_zero hl).const_mul K
  rw [mul_zero] at h
  exact h

namespace Limit
variable (e : Limit D m₀ y)
include e

theorem negative_iff (hl : 2 ≤ l.val) :
    total y < 0 ↔ ∃ b, subtotal y b < -bound l (coefficient r g) b := by
  constructor
  · intro h
    have n := (Profile.sums e.sums).add (radius_limit hl (coefficient r g))
    rw [add_zero] at n
    obtain ⟨b,d⟩ := (n.eventually (gt_mem_nhds h)).exists
    exact ⟨b,lt_neg_iff_add_neg.mpr d⟩
  rintro ⟨b,q⟩
  linarith only [q,(abs_le.mp (e.tail b)).2]

theorem signal (hl : 2 ≤ l.val) (neg : total y < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → ∃ t : ℝ, ∃ h : Geometry L t,
      distance L t < d ∧ distance L t^5 * (mixed hg h 1).im < -ε ∧ Signal hg h := by
  refine ⟨-total y / 2,by linarith,fun d hd => ?_⟩
  have a := e.response.eventually (gt_mem_nhds (show total y < -(-total y/2) by linarith))
  have n := (sep_limit L).comp ((short_separation hl v).comp e.unbounded)
  obtain ⟨i,h,k⟩ := (a.and (n.eventually (gt_mem_nhds hd))).exists
  let m := separationIndex v l (m₀ i)
  have b : distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im < -(-total y/2) := h
  exact ⟨_,geom m hL,k,b,signal_of_negative hg _
    (neg_of_mul_neg_right (b.trans (by linarith)) (pow_pos (geom _ hL).distance_pos 5).le)⟩

variable {D' : Run S r hL hg v P} {y' : Array3}

/-- Choices of fine meshes, charts and lifts may affect the separate
contributions. They cannot change their sum on a common subsequence. -/
theorem unique_total (e' : Limit D' m₀ y') : total y = total y' :=
  tendsto_nhds_unique e.response e'.response

#print axioms negative_iff
#print axioms signal
#print axioms unique_total
end Limit
end Profile
end YMCS.Torus.ParityClover.Grid
end
