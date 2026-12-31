import JetLagPrefix
/-!
# Uniformly close short prefixes on the entire high-field box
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


lemma single_price (j : Fin 2) (U : t.Domain i) (u : t.Inside i U) :
    ‖t.shortMark i hn j U - t.shortSingle i c n j U‖ ≤
      markMass r 16 z / (t.frame i).scale^16 := by
  let y := u.choose
  rw [t.segment_mark i hn y U u.choose_spec j,shortSingle,approximate,dif_pos u,← sum_sub_distrib]
  have g := r.K_pos
  have k := t.positive
  have a := powerPrice_pos p.room.scale (2*(4+16))
  have b := mul_le_mul_of_nonneg_left (t.prefix_single i.isLt.le 15)
    (by positivity : 0 ≤ r.K * powerPrice p.ε (2*(4+16)) * z^3)
  simp only [mul_sum,← mul_div_assoc,mul_one] at b
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (b.trans_eq (by unfold markMass; ring)))
  refine le_trans (sum_le_sum fun m x => ?_) (sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset (fun m _ _ => ?_))
  · exact y.high_single c 16 j m ((in_segment m).mp x).2
  have d := one_pos.trans_le (t.one_at m.isLt)
  positivity

theorem bond_close (small : z ≤ 1) :
    (t.system i).Near (t.shortBond i hn) (t.shortPair i q c n)
      (bondNumerator r z (t.system i).β / (t.system i).β^(4*4)) := by
  intro T Y b
  obtain ⟨u,a,e⟩ := (t.system i).chart_reach T Y b
  refine (t.pair_price i hn q c small _ (t.inside i _ ⟨u,a⟩ e)).trans_eq ?_
  have v := one_pos.trans_le (t.beta i)
  rw [← t.before i]
  change _ / (t.system i).β^10 = _
  unfold bondNumerator
  field_simp

theorem mark_close (j : Fin 2) :
    (t.system i).Near (t.shortMark i hn j) (t.shortSingle i c n j)
      (markMass r 16 z / (t.system i).β^(4*4)) := by
  intro T Y b
  obtain ⟨u,a,e⟩ := (t.system i).chart_reach T Y b
  refine (t.single_price i hn c j _ (t.inside i _ ⟨u,a⟩ e)).trans_eq ?_
  rw [← t.before i]
  rfl

#print axioms bond_close
#print axioms mark_close
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
