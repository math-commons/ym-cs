import JetRefineFirst
/-!
# Tracing the restricted conditional laws back to the microscopic action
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

theorem start_law :
    (t.system 0).laws = Laws.start _ (t.system 0).β k := by
  have e := (t.incoming 0).trans t.bare
  have a : (t.edge 0).first = t.frame 0 := t.before 0
  rw [← a] at e
  exact eq_of_heq (Sigma.mk.inj e).2

theorem successive (i j : Fin (h.n+1)) (u : i.val+1 = j.val) :
    (t.edge i).outLaw = (t.edge j).inLaw := by
  rw [t.outgoing,t.incoming,u]

theorem next_law (i j : Fin (h.n+1)) (u : i.val+1 = j.val) :
    HEq (t.system j).laws
      ((t.system i).laws.out (t.system i).window.cut (t.system i).hε) :=
  (Sigma.mk.inj (t.successive i j u).symm).2

theorem first_empty (e : t.Empty) : (t.edge 0).d.ψ = (fun _ => 0) := by
  have a : (t.edge 0).first = t.frame 0 := t.before 0
  unfold Empty at e
  rw [← a] at e
  exact e

theorem first_exact (empty : t.Empty) (V : Field (t.system 0).M)
    (b : Reenters p.t p.c V) :
    (t.edge 0).e.ψ V = (t.system 0).covariance V - (t.system 0).covariance 1 := by
  have q (Y : Field (t.system 0).M) :
      (t.edge 0).w.connected (t.edge 0).d Y = (t.system 0).covariance Y := by
    change (t.system 0).conditional (t.edge 0).d.ψ Y + _ = _
    rw [t.first_empty empty]
    simp [PairStep.conditional,markedPush,Comparison.Cut.applyK]
    rfl
  rw [(t.edge 0).exactStep.centered _ b]
  exact congrArg₂ (· - ·) (q V) (q 1)

#print axioms start_law
#print axioms next_law
#print axioms first_exact
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
