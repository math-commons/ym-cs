import JetMixed
import WilsonFaceSum
/-!
# Passing the mixed increment to an unrestricted normalized law

Use the two grid receipts, the edge toll, and the exact compact transfer
only on the flat region. Outside this region the chosen extensions need
only be measurable and bounded. A previously accumulated scalar has been
subtracted on both sides of the transfer.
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
variable {k : ℤ} {s : PairStep k} {a : Inherited s}

structure Transport (a : Inherited s) where
  I : Laws (Cells.fine s.l s.M)
  N : Shape
  initial : Laws N
  i : ℕ
  A : ℝ
  C : ℝ
  ρ : ℝ
  pos : 0 < ρ
  prev : GridReceipt s.p s.γ s.ξ A C ρ i s.β initial I s.laws
  next : GridReceipt s.p s.γ s.ξ A C ρ (i+1) s.output initial
    (I.out (Comparison.Cut.whole s.l s.M) s.hε) (s.laws.out s.window.cut s.hε)
  toll : EdgeToll s.p ρ i s.β s.laws s.window.cut s.hε
  g : Field s.M → ℂ
  b : ℝ
  bn : 0 ≤ b
  flat : FiberGap s.window.cut (heat s.τ s.ε) s.p.r₀ 0 s.laws a.centered g
  source : PricedField b a.centered
  target : PricedField b g

namespace Transport
variable (v : Transport a)

def rate := reduced s.l v.ρ / 8

lemma rate_pos : 0 < v.rate := div_pos (reduced_pos s.l v.pos) (by norm_num)

def whole := v.I.out (Comparison.Cut.whole s.l s.M) s.hε

def increment := v.g 1 - alone s

def residual (V : Field s.M) := v.g V - v.increment

def exit := v.whole.normalizedProbe v.residual

lemma at_zero : v.increment = a.change + s.value := by
  have p : Forest.flat s.p.r₀ (expPoint s.p.t (0 : AngleSlot s.M → ℝ)) := by
    rw [Continuation.exp_zero]
    intro x i j
    simpa [Torus.face,Forest.at_one] using s.p.small.le
  have h := v.flat _ p
  rw [zero_mul] at h
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  rw [← a.centered_read,eq,mul_div_cancel_right₀ _ (live s),Continuation.exp_zero,increment]

lemma recenter {M : Shape} (I : Laws M) (ht : I.trace ≠ 0) {f : Field M → ℂ} {b : ℝ}
    (h : PricedField b f) (u : ℂ) :
    I.normalizedProbe (fun U => f U - u) = I.normalizedProbe f - u := by
  have p := h.integral I
  have t := I.ia.const_mul u
  have q : I.probe (fun U => f U - u) = I.probe f - u * I.trace := by
    rw [Laws.probe,Laws.probe,Laws.trace,← integral_const_mul,← integral_sub p t]
    simp only [sub_mul]
  rw [Laws.normalizedProbe,q,sub_div,mul_div_cancel_right₀ _ ht]
  rfl

lemma exit_eq : v.exit = v.whole.normalizedProbe v.g - (a.change + s.value) := by
  unfold exit residual
  rw [recenter v.whole (norm_pos_iff.mp v.next.weight.1) v.target,v.at_zero]

theorem compare :
    ‖a.incoming v.I - v.exit - (a.change + s.value)‖ ≤ 5*v.b*exp (-(v.rate*s.output)) := by
  have le : s.output ≤ s.β := div_le_self v.prev.pos.le (by exact_mod_cast s.l.pos)
  have z := FiberGap.normalized s.hε v.prev v.next v.toll le v.pos v.flat v.bn le_rfl
    v.source v.target
  rw [zero_mul,add_zero] at z
  rw [v.exit_eq,← sub_add,add_sub_cancel_right]
  exact z

#print axioms at_zero
#print axioms compare
end Transport
end PairStep.Inherited
end YMCS.Marked.XJ.Match.Compatible
end
