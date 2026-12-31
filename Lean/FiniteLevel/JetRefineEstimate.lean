import JetRefineSum
/-!
# Replacing the three incoming Gaussian terms on a genuine history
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
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

variable (i : Fin (h.n+1)) (q : t.Readings) (c : t.Expansions)

def bondNumerator (r : Rule p) (z B : ℝ) := 8*r.lump*z^3*B^6

theorem near_fine (empty : t.Empty) (small : z ≤ 1) :
    (t.system i).Near (t.diff i) (t.incomingBond i q c 16)
      (bondNumerator r z (t.system i).β / (t.system i).β^16) := by
  intro T Y b
  obtain ⟨u,a,e⟩ := (t.system i).chart_reach T Y b
  have h := t.inside i _ ⟨u,a⟩ e
  have d : ∀ U, t.Inside i U →
      ‖t.diff i U - t.incomingBond i q c 16 U‖ ≤ 8*r.lump*z^3 / (t.frame i).scale^10 := by
    intro U k
    rw [t.sample_bond i U k.choose k.choose_spec,incomingBond,approximate,dif_pos k]
    exact k.choose.fine_deviation c q small i.isLt.le empty
  refine (d _ h).trans_eq ?_
  have v := one_pos.trans_le (t.beta i)
  rw [← t.before i]
  change _ / (t.system i).β^10 = _
  unfold bondNumerator
  field_simp

def fromBond := (q i).differenceMean.estimatedMean (t.incomingBond i q c 16) 4

def fromRight := (q i).right.estimatedPair 0 (t.incomingMark i c 16 1) 4

def fromLeft := (q i).left.estimatedPair 1 (t.incomingMark i c 16 0) 4

def meanBill (r : Rule p) (z B : ℝ) :=
  (weight (r.oddBond z B) + 2*bondNumerator r z B) / B^8

def pairBill (r : Rule p) (z B : ℝ) :=
  2*weight (r.leaf z B)*((weight (r.oddLeaf z B) + 2*markMass r 16 z) / B^8)

theorem price_bond (empty : t.Empty) (small : z ≤ 1) :
    |(q i).differenceMean.carryBase.im - t.fromBond i q c| ≤ meanBill r z (t.system i).β :=
  (q i).differenceMean.estimate_mean (m:=4) (C:=bondNumerator r z (t.system i).β)
    (t.beta i) (t.near_fine i q c empty small)

theorem price_right :
    |(q i).right.directBase.im - t.fromRight i q c| ≤ pairBill r z (t.system i).β :=
  (q i).right.estimate_right (m:=4) (C:=markMass r 16 z)
    (t.beta i) (t.near_mark i c 15 1)

theorem price_left :
    |(q i).left.directBase.im - t.fromLeft i q c| ≤ pairBill r z (t.system i).β :=
  (q i).left.estimate_left (m:=4) (C:=markMass r 16 z)
    (t.beta i) (t.near_mark i c 15 0)

#print axioms price_bond
#print axioms price_right
#print axioms price_left
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
