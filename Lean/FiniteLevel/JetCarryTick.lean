import JetCarryTransport
import JetCarryControls
import JetShadeTrace
/-!
# A verified step of the cluster history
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
open Cluster PairStep PairStep.Inherited

structure Tick (k : ℤ) (P : Controls) (z : ℝ) where
  s : PairStep k
  a : Inherited s
  v : a.Transport
  gap : P.c * (z*s.output) ≤ s.separation
  width : P.δ ≤ s.p.ε
  small : ∀ j, s.w j ≤ P.K * s.output * (z*s.output)^3
  close : z*s.output ≤ 1 → a.w 0 ≤ P.B * s.output * (z*s.output)^3
  far : 1 < z*s.output → a.w 0 ≤ P.B * s.output * (z*s.output)^6 * exp (-(2*P.c*(z*s.output)))
  rate : P.η ≤ v.rate
  inner : z*s.output ≤ 1 → v.b ≤ P.U * s.output ^ P.m * (z*s.output)^3
  outer : 1 < z*s.output → v.b ≤ P.U * s.output ^ P.m
  last : s.output ≤ P.F → ‖alone s‖ ≤ P.P * z^3

def Tick.before {P : Controls} {z : ℝ} (t : Tick k P z) : Sample :=
  ⟨_,t.v.I,t.a.centered⟩

def Tick.after {P : Controls} {z : ℝ} (t : Tick k P z) : Sample :=
  ⟨_,t.v.whole,t.v.residual⟩

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (e : State r X z w.D.output w.F)
variable {m : ℝ}
  (u : w.Follows d e) (hm : 0 ≤ m)
  (h : Back r X z m w.D.output w.F w.whole) (v : Front ρ w.I d)

lemma close : w.x ≤ 1 → (w.old d).w 0 ≤ r.budget * w.F * w.x^3 := by
  intro _
  have u := w.xp
  have := r.decay
  have := r.budget_pos
  have := w.fp
  have b := w.bond_price d
  unfold units at b
  rw [← mul_assoc] at b
  exact b.trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

lemma far (q : 1 < w.x) :
    (w.old d).w 0 ≤ r.budget * w.F * w.x^6 * exp (-(2*r.c*w.x)) := by
  have := r.budget_pos
  have := w.fp
  refine (w.bond_price d).trans ?_
  change r.budget * (w.F*w.x^3) * _ ≤ _
  rw [← mul_assoc]
  gcongr
  · exact q.le
  · decide

include u hm h v

set_option maxHeartbeats 800000 in
theorem tick (sh : OddState d) (hz : z ≤ 1) (hρ : 0 < ρ) {T : ℝ} (ht : 0 ≤ T) :
    ∃ t : Tick k (r.controls hρ hm ht) z,
      t.before = d.sample w.I ∧ t.after = e.sample w.whole ∧
      t.s.output = w.F ∧ t.v.massCost = 1+exp (massPrice p w.G w.C w.F w.M) ∧
      (Passage.mk w d e u sh).realizes t.a := by
  obtain ⟨V,vi,vo,vr,vl,vb,vm⟩ := w.assemble d e u hm h v
  have fw := r.threshold_one.trans w.floor
  have gap : r.c * w.x ≤ (w.step d).separation := by
    have q : 3*r.c*w.x ≤ (w.step d).separation := w.gap
    have t := mul_pos r.decay w.xp
    linarith
  have low := r.cap_units (ρ:=ρ) (m:=m) w.hz.le fw
  have high := r.cap_all (ρ:=ρ) (m:=m) w.hz.le hz fw
  have prod := w.alone_price d e u hm h v
  refine ⟨⟨w.step d,w.old d,V,gap,le_rfl,?_,w.close d,w.far d,vl.ge,?_,?_,?_⟩,?_,?_,rfl,vm,rfl⟩
  · intro i
    exact (w.leaf_price d i).trans_eq (mul_assoc _ _ _).symm
  · exact fun q => vb.trans_le (low q)
  · exact fun _ => vb.trans_le high
  · exact fun ht' => prod.trans (r.stop_bound w.hz.le hz w.fp.le ht')
  · change Cluster.Sample.mk _ V.I (w.old d).centered = _
    rw [vi,w.input_eq]
    rfl
  · change Cluster.Sample.mk _ V.whole V.residual = _
    rw [vo,vr]
    rfl

#print axioms tick
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
