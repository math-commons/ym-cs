import JetRefineSample
/-!
# Uniform estimates at every reachable incoming configuration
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

variable (i : Fin (h.n+1)) (q : t.Readings) (c : t.Expansions) (n : ℕ)

def incomingBond := t.approximate i (fun y => y.deviation q n c)

def incomingMark (j : Fin 2) := t.approximate i (fun y => y.sumMark c n j)

theorem approx_bond (empty : t.Empty) (U : t.Domain i) (b : t.Inside i U) :
    ‖t.diff i U - t.incomingBond i q c n U‖ ≤
      4*r.mass n / (t.edge i).w.β^n := by
  rw [t.sample_bond i U b.choose b.choose_spec,incomingBond,approximate,dif_pos b]
  exact (b.choose.high_deviation q n c i.isLt.le empty).trans_eq (by rw [← t.before i]; rfl)

theorem approx_mark (j : Fin 2) (U : t.Domain i) (b : t.Inside i U) :
    ‖(t.tests i).ref.δ j U - t.incomingMark i c (n+1) j U‖ ≤
      markMass r (n+1) z / (t.edge i).w.β^(n+1) := by
  rw [t.sample_mark i U b.choose b.choose_spec j,incomingMark,approximate,dif_pos b]
  exact (b.choose.high_individual c n j i.isLt.le).trans_eq (by rw [← t.before i]; rfl)

#print axioms approx_bond
#print axioms approx_mark
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
