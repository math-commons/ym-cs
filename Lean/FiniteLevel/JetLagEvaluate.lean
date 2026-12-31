import JetLagViews
import JetLagNear
/-!
# Testing the three shortened fields by displaced-link probes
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


variable (v : t.Views n)

def lagMean := (v i hn).mean.estimatedMean (t.shortPair i q c n) 4
def lagRight := (v i hn).right.estimatedPair 0 (t.shortSingle i c n 1) 4
def lagLeft := (v i hn).left.estimatedPair 1 (t.shortSingle i c n 0) 4

lemma double_mean (small : z ≤ 1) :
    |(v i hn).mean.carryBase.im - t.lagMean i hn q c v| ≤ 2*meanBill r z (t.system i).β := by
  refine ((v i hn).mean.estimate_mean (m:=4) (C:=bondNumerator r z (t.system i).β)
    (t.beta i) (t.bond_close i hn q c small)).trans ?_
  let B := (t.system i).β
  change (weight (2*r.oddBond z B) + 2*bondNumerator r z B) / B^8 ≤ 2*meanBill r z B
  rw [meanBill,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a := r.lump_pos
  have x := t.positive
  have m : 0 ≤ bondNumerator r z B := by unfold bondNumerator; positivity
  unfold weight
  linarith only [m]

include t in
lemma double_pair (b : 0 < B) :
    2*weight (r.leaf z B)*((weight (2*r.oddLeaf z B) + 2*markMass r 16 z) / B^8) ≤
      2*pairBill r z B := by
  have x := t.positive
  have u := r.K_pos
  have w := powerPrice_pos p.room.scale (2*(4+16))
  have d := r.size
  have f := r.reserve_pos
  have e : 0 ≤ weight (r.leaf z B) := by
    unfold weight Rule.leaf Rule.mult units
    positivity
  have m : 0 ≤ markMass r 16 z := by unfold markMass; positivity
  rw [pairBill,mul_left_comm (2:ℝ) (2*weight _),← mul_div_assoc (2:ℝ)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
  unfold weight
  linarith only [m]

lemma double_right :
    |(v i hn).right.directBase.im - t.lagRight i hn c v| ≤ 2*pairBill r z (t.system i).β :=
  ((v i hn).right.estimate_right (m:=4) (C:=markMass r 16 z)
    (t.beta i) (t.mark_close i hn c 1)).trans (t.double_pair (one_pos.trans_le (t.beta i)))

lemma double_left :
    |(v i hn).left.directBase.im - t.lagLeft i hn c v| ≤ 2*pairBill r z (t.system i).β :=
  ((v i hn).left.estimate_left (m:=4) (C:=markMass r 16 z)
    (t.beta i) (t.mark_close i hn c 0)).trans (t.double_pair (one_pos.trans_le (t.beta i)))

#print axioms double_mean
#print axioms double_left
#print axioms double_right
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
