import JetRelayPath
/-!
# Reading the same conditional pair at successive points of a path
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

abbrev Expansions := ∀ i, ((t.edge i).w.old (t.edge i).d).Resolution

theorem expansions : Nonempty t.Expansions :=
  ⟨fun i => Classical.choice ((t.edge i).w.old (t.edge i).d).has_rows⟩

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
def bond (j : ℕ) := (t.frame j).bond (y.pt j)
def mark (a : Fin 2) (j : ℕ) := (t.frame j).mark (y.pt j) a

def point (i : Fin (h.n+1)) := Frame.move (t.after i).symm (y.pt (i.val+1))

lemma bond_out (i : Fin (h.n+1)) :
    y.bond (i.val+1) = (t.edge i).e.ψ ((t.edge i).last.atPoint (y.point i)) :=
  (Frame.move_bond (t.after i).symm (y.pt (i.val+1))).symm

lemma bond_in (i : Fin (h.n+1)) (q : i.val < m) :
    y.bond i = (t.edge i).d.ψ ((t.edge i).w.lift ((t.edge i).last.atPoint (y.point i))) := by
  rw [bond,y.steps i q,lift,Frame.move_bond]
  exact congrArg (t.edge i).d.ψ ((t.edge i).back_read (y.point i))

lemma mark_out (a : Fin 2) (i : Fin (h.n+1)) :
    y.mark a (i.val+1) = (t.edge i).e.φ a ((t.edge i).last.atPoint (y.point i)) :=
  (Frame.move_mark (t.after i).symm (y.pt (i.val+1)) a).symm

lemma mark_in (a : Fin 2) (i : Fin (h.n+1)) (q : i.val < m) :
    y.mark a i = (t.edge i).d.φ a ((t.edge i).w.lift ((t.edge i).last.atPoint (y.point i))) := by
  rw [mark,y.steps i q,lift,Frame.move_mark]
  exact congrArg ((t.edge i).d.φ a) ((t.edge i).back_read (y.point i))

def term (v : t.Expansions) (n : ℕ) (i : Fin (h.n+1)) :=
  (t.edge i).w.centeredAt (t.edge i).d (v i) n (y.point i).val

theorem step (v : t.Expansions) (n : ℕ) (hn : n ≤ 2) (i : Fin (h.n+1)) (q : i.val < m) :
    ‖y.bond (i.val+1) - y.bond i - y.term v n i‖ ≤ 2*r.error n z (h.x i) := by
  rw [y.bond_out,y.bond_in i q,h.physical.spacing i,(t.edge i).output (t.same i)]
  exact (t.edge i).w.centered_estimate _ _ (v i) (t.edge i).exactStep (y.point i).property n hn

#print axioms expansions
#print axioms step
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
