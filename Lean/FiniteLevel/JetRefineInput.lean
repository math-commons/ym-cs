import JetRefineCore
/-!
# Chart transport covers every displacement needed by the Gaussian probes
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

def system := (t.edge i).w.step (t.edge i).d

theorem near_bond (empty : t.Empty) :
    (t.system i).Near (t.diff i) (t.incomingBond i q c n)
      (4*r.mass n / (t.system i).β^n) := by
  intro T Y b
  obtain ⟨u,a,e⟩ := (t.system i).chart_reach T Y b
  exact t.approx_bond i q c n empty _ (t.inside i _ ⟨u,a⟩ e)

theorem near_mark (j : Fin 2) :
    (t.system i).Near ((t.tests i).ref.δ j) (t.incomingMark i c (n+1) j)
      (markMass r (n+1) z / (t.system i).β^(n+1)) := by
  intro T Y b
  obtain ⟨u,a,e⟩ := (t.system i).chart_reach T Y b
  exact t.approx_mark i c n j _ (t.inside i _ ⟨u,a⟩ e)

lemma beta : 1 ≤ (t.system i).β :=
  r.threshold_one.trans (t.edge i).w.start

#print axioms near_bond
#print axioms near_mark
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
