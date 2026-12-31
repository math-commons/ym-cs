import JetMeanScales
import PushTrace
/-!
# Exact scalar increment for a mixed marked observable

Subtract the previous connected value before comparing the whole and
restricted transitions. This avoids paying for an accumulated constant
when the regular region fails.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep.Inherited
variable {k : ℤ} {s : PairStep k} (a : Inherited s)

/-- The two-mark incoming moment reconstructed from its connected part. -/
def mixed (U : Field (Cells.fine s.l s.M)) :=
  a.field 0 U + sampleWord s.φ univ U

def centered (U : Field (Cells.fine s.l s.M)) := a.mixed U - a.rest

def alone (s : PairStep k) := averageMark s.window.cut (heat s.τ s.ε) s.laws s.φ 0 (expPoint s.p.t 0) *
  averageMark s.window.cut (heat s.τ s.ε) s.laws s.φ 1 (expPoint s.p.t 0)

def incoming (I : Laws (Cells.fine s.l s.M)) := I.normalizedProbe a.centered

lemma integrated {M : Shape} (I : Laws M) {f : Field M → ℂ} (b : Bounded f) :
    Integrable (fun U => f U * I.a U) (prior M) := by
  obtain ⟨_,_,h⟩ := b.bound
  exact I.ia.bdd_mul b.meas.aestronglyMeasurable (Eventually.of_forall h)

lemma live (s : PairStep k) :
    s.window.cut.applyK (heat s.τ s.ε) s.laws.a (expPoint s.p.t 0) ≠ 0 :=
  (s.cut.live .signed).2 _ (by rw [norm_zero]; exact s.p.room.live.trans s.p.room.strict)

lemma marked_add (s : PairStep k) {f g : Field (Cells.fine s.l s.M) → ℂ}
    (p : Bounded f) (q : Bounded g) (V : Field s.M) :
    markedPush s.window.cut (heat s.τ s.ε) s.laws (fun U => f U + g U) V =
      markedPush s.window.cut (heat s.τ s.ε) s.laws f V +
      markedPush s.window.cut (heat s.τ s.ε) s.laws g V := by
  have i := s.window.cut.fiber s.hε (integrated s.laws p) V
  have j := s.window.cut.fiber s.hε (integrated s.laws q) V
  rw [markedPush,markedPush,markedPush,Comparison.Cut.applyK,Comparison.Cut.applyK,
    Comparison.Cut.applyK,← integral_add i j]
  simp only [add_mul,smul_add]

lemma mixed_read :
    markedPush s.window.cut (heat s.τ s.ε) s.laws a.mixed (expPoint s.p.t 0) /
      s.window.cut.applyK (heat s.τ s.ε) s.laws.a (expPoint s.p.t 0) - alone s =
        a.mean + s.value := by
  have p : Bounded (sampleWord s.φ univ) := bounded_all (fun i => (s.valid i).1) _
  unfold mixed
  rw [marked_add s (a.valid 0).1 p,add_div,sub_eq_add_neg,add_assoc]
  rfl

lemma shift_read (V : Field s.M) :
    markedPush s.window.cut (heat s.τ s.ε) s.laws a.centered V =
      markedPush s.window.cut (heat s.τ s.ε) s.laws a.mixed V -
        a.rest * s.window.cut.applyK (heat s.τ s.ε) s.laws.a V := by
  have v := integrated s.laws (a.valid 0).1
  have w := integrated s.laws
    (show Bounded (sampleWord s.φ univ) from bounded_all (fun i => (s.valid i).1) _)
  have u : Integrable (fun U => a.mixed U * s.laws.a U) (prior (Cells.fine s.l s.M)) := by
    simp only [mixed,add_mul]
    exact v.add w
  have i := s.window.cut.fiber s.hε u V
  have j := (s.window.cut.fiber s.hε s.laws.ia V).const_mul a.rest
  rw [markedPush,markedPush,Comparison.Cut.applyK,Comparison.Cut.applyK,Comparison.Cut.applyK,
    ← integral_const_mul,← integral_sub i j]
  simp only [centered,sub_mul,smul_sub,mul_smul_comm]

theorem centered_read :
    markedPush s.window.cut (heat s.τ s.ε) s.laws a.centered (expPoint s.p.t 0) /
      s.window.cut.applyK (heat s.τ s.ε) s.laws.a (expPoint s.p.t 0) - alone s =
        a.change + s.value := by
  rw [shift_read,sub_div,mul_div_cancel_right₀ _ (live s),sub_right_comm,mixed_read,change]
  ring

#print axioms centered_read
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
