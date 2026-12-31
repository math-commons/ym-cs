import JetLagDiscount
/-!
# A geometrically small total price for removing older insertions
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

variable (i : Fin (h.n+1)) (n : ℕ)

def pastAt (b : n ≤ i.val) : Old (t.edge i).first n :=
  Old.move ((congrArg t.frame (Nat.sub_add_cancel b)).trans (t.before i).symm)
    (t.past (i.val-n) n (by omega))

def localInput (b : n ≤ i.val) :=
  (t.tests i).recent (t.pastAt i n b).bond.field (fun j => ((t.pastAt i n b).mark j).field)

lemma removal (b : n ≤ i.val) :
    |(t.tests i).full - t.localInput i n b| ≤ factor l n * bill (h:=h) (r:=r) i := by
  let u := t.pastAt i n b
  let w := (t.edge i).w
  let P := t.tests i
  have a := (r.threshold_floor.trans w.start)
  have v := factor_pos l n
  have f : (t.system i).TestField 0 u.bond.field (factor l n * P.smallBond) :=
    ⟨u.bond.valid,mul_pos v P.inherited.pos,u.bond.size.here a⟩
  have g (j) : (t.system i).TestField j (u.mark j).field (factor l n * P.smallLeaf) :=
    ⟨(u.mark j).valid,mul_pos v (P.ref.small j).pos,(u.mark j).size.here a⟩
  have m := P.remove_earlier (g:=fun j => (u.mark j).field) f g
  rw [localInput,m,add_sub_cancel_left]
  exact (P.discounted (g:=fun j => (u.mark j).field) f g v.le).trans
    (mul_le_mul_of_nonneg_left (t.bill_at i) v.le)

def retained :=
  if b : n ≤ i.val then t.localInput i n b else (t.tests i).full

theorem retain_error :
    |(t.tests i).full - t.retained i n| ≤ factor l n * bill (h:=h) (r:=r) i := by
  unfold retained
  split
  · exact t.removal i n ‹_›
  rw [sub_self,abs_zero]
  have u := r.passed_pos
  have v := r.direct_pos
  have w := t.xpos i
  have x := t.positive
  have y := factor_pos l n
  unfold bill
  positivity

#print axioms removal
#print axioms retain_error
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
