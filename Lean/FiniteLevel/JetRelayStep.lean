import JetRelayCharge
/-!
# The centered connected increment on any retained chart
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
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)
variable (v : PairStep.Inherited.Resolution (w.old d))
  {u : AngleSlot w.M → ℝ}

lemma at_identity : w.connected d 1 = w.increment d := by
  have q := (w.old d).combined_zero
  rw [w.rest,sub_zero] at q
  exact q

def contribution (n : ℕ) (u : AngleSlot w.M → ℝ) :=
  v.passedAt (2*(1+n)) u + v.directAt (2*(2+n)) u

def centeredAt (n : ℕ) (u : AngleSlot w.M → ℝ) :=
  w.contribution d v n u - w.contribution d v n 0

theorem raw_estimate (b : ‖u‖ ≤ p.c) (n : ℕ) (hn : n ≤ 2) :
    ‖w.connected d (expPoint (M:=w.M) p.t u) - d.ψ (w.lift (expPoint p.t u)) -
      w.contribution d v n u‖ ≤ r.error n z w.x := by
  have h := (v.passed_estimate (u:=u) b (1+n)).trans (w.mean_pay d n hn)
  have k := (v.direct_estimate (u:=u) b (2+n)).trans (w.pair_pay d n hn)
  rw [w.edge.center.read d.valid.2 b,connected,PairStep.Inherited.combined,
    add_sub_right_comm,contribution,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h k)

theorem origin_estimate (n : ℕ) (hn : n ≤ 2) :
    ‖w.increment d - w.contribution d v n 0‖ ≤ r.error n z w.x := by
  have h := w.raw_estimate d v (u:=0) (by simpa using p.room.live.le) n hn
  rw [w.edge.center.read d.valid.2 (by simpa using p.room.live.le),
    Continuation.exp_zero,center_one,d.zero,sub_zero] at h
  have q := w.at_identity d
  rw [← q]
  exact h

theorem centered_estimate (f : w.Follows d e) (b : ‖u‖ ≤ p.c) (n : ℕ) (hn : n ≤ 2) :
    ‖e.ψ (expPoint p.t u) - d.ψ (w.lift (expPoint p.t u)) -
      w.centeredAt d v n u‖ ≤ 2*r.error n z w.x := by
  have h := w.raw_estimate d v b n hn
  have k := w.origin_estimate d v n hn
  have q := w.at_identity d
  rw [f.centered _ (in_patch ⟨u,b,rfl⟩),q,centeredAt,two_mul]
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add h k))
  congr 1
  ring!

#print axioms raw_estimate
#print axioms origin_estimate
#print axioms centered_estimate
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
