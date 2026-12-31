import JetLawCosts
/-!
# Decomposition into a measured matrix contribution, residual density and earlier sources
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
variable (q : t.Readings) (v : t.Expansions)

def chart (i : Fin (h.n+1)) : CoreForm (t.system i).E p.t 0 :=
  (t.system i).probeCore (q i).realMean.carry

def main (i : Fin (h.n+1)) := matrixPart (t.chart q i) (q i)
def residual (i : Fin (h.n+1)) := higherPart (q i)
def transport (i : Fin (h.n+1)) :=
  (q i).differenceMean.estimatedMean (t.sourceBond i v) 4 +
    (q i).right.estimatedPair 0 (t.drifts v i 1) 4 +
    (q i).left.estimatedPair 1 (t.drifts v i 0) 4

lemma components (i : Fin (h.n+1)) :
    t.responseAt q v i = t.main q i + t.residual q i + t.transport q v i := by
  exact congrArg (· + t.transport q v i) (density_split (t.chart q i) (q i))

lemma main_charge (i : Fin (h.n+1)) :
    |t.main q i| ≤ bill (r:=r) (h:=h) i :=
  (sizes (t.chart q i) (q i)).1.trans ((within_budget _).trans (t.bill_at i))

lemma residual_charge (i : Fin (h.n+1)) :
    |t.residual q i| ≤ bill (r:=r) (h:=h) i :=
  (sizes (t.chart q i) (q i)).2.trans ((within_budget _).trans (t.bill_at i))

lemma input_charge (i : Fin (h.n+1)) :
    |(q i).incoming| ≤ bill (r:=r) (h:=h) i + excess (r:=r) (h:=h) i :=
  (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((test_size (q i)).trans (add_le_add (t.bill_at i) (t.excess_at i))))

lemma transport_error (e : t.RealStart) (empty : t.Empty) (small : z ≤ 1) :
    ∑ i, |(q i).incoming - t.transport q v i| ≤ 2*probeCost r*z^3 := by
  have h := t.propagated_error q v empty small
  simp_rw [t.response_eq q v e,Split.Terms.total,responseAt,add_sub_add_left_eq_sub] at h
  exact h

#print axioms components
#print axioms residual_charge
#print axioms transport_error
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
