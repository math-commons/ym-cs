import JetLagRecent
/-!
# Short mark and connected prefixes on the same lifted configurations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow

variable (i : Fin (h.n+1)) {n : ℕ} (hn : n ≤ i.val)
variable (q : t.Readings) (c : t.Expansions)

def shortPair (n : ℕ) := t.approximate i (fun y =>
  ∑ j ∈ segment (h.n+1) i.val n, (y.term c 16 j - y.correction q 16 j))

def shortSingle (n : ℕ) (j : Fin 2) := t.approximate i (fun y =>
  ∑ k ∈ segment (h.n+1) i.val n, y.moveMark c 16 j k)

theorem pair_price (small : z ≤ 1) (U : t.Domain i) (u : t.Inside i U) :
    ‖t.shortBond i hn U - t.shortPair i q c n U‖ ≤ 8*r.lump*z^3 / (t.frame i).scale^10 := by
  let y := u.choose
  rw [t.segment_bond i hn y U u.choose_spec,shortPair,approximate,dif_pos u,← sum_sub_distrib]
  have h' := mul_le_mul_of_nonneg_left (t.weighted_sum i.isLt.le small) (by norm_num : (0:ℝ) ≤ 4)
  rw [mul_sum] at h'
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (h'.trans_eq (by ring)))
  refine le_trans (sum_le_sum fun j a => ?_) (sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset (fun j _ _ => ?_))
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add
      (y.high_step c 16 j ((in_segment j).mp a).2) (y.real_price q 16 j)).trans_eq (by ring))
  have v := r.major_pos (t.xpos j) 16
  positivity

#print axioms pair_price
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
