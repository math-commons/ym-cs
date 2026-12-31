import JetCarryCaps
/-!
# The exact edge transport with uniformly controlled extensions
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
variable {m : ℝ}
  (u : w.Follows d e) (hm : 0 ≤ m)
  (h : Back r X z m w.D.output w.F w.whole) (v : Front ρ w.I d)

lemma units_mono : units z w.F ≤ units z w.β :=
  (le_mul_of_one_le_left (units_pos w.hz w.fp).le (by norm_num : (1:ℝ) ≤ 2)).trans w.scaled

include u hm h v

theorem target_price : PricedField (r.bound ρ m z w.β) (w.target d e) := by
  have t := e.priced w.hz w.pos hm (r.threshold_one.trans w.floor) h (w.forward d e u v)
  have a := (w.increment_bound d).trans
    ((le_mul_of_one_le_left (r.bond_pos w.hz w.floor).le (by norm_num : (1:ℝ) ≤ 2)).trans
      (Rule.cap_bond w.hz w.floor))
  refine ⟨t.1.add measurable_const,fun V => ?_⟩
  refine (norm_add_le _ _).trans ((add_le_add (t.2 V) a).trans ?_)
  change r.bound ρ m z w.F + r.mixedCap * units z w.F ≤ _
  rw [Rule.bound,Rule.bound,add_right_comm,← mul_add,← two_mul]
  have f := units_pos w.hz w.fp
  have aj := r.lead_pos w.pos hm
  exact add_le_add (mul_le_mul_of_nonneg_left w.scaled r.mixedCap_pos.le)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left w.units_mono aj.le) 2)

theorem assemble :
    ∃ V : (w.old d).Transport,
      V.I = w.I ∧ V.whole = w.whole ∧ V.residual = e.observable ∧
      V.rate = exponent l ρ ∧ V.b = r.bound ρ m z w.β ∧
      V.massCost = 1+exp (massPrice p w.G w.C w.F w.M) := by
  have t := d.priced w.hz w.pos hm (r.threshold_one.trans w.start) (w.backward hm h) v
  rw [← w.input_eq] at t
  let V : (w.old d).Transport := ⟨w.I,w.N,w.W,w.j,w.G,w.C,ρ,w.pos,w.prev,w.next,
    w.loss,w.target d e,r.bound ρ m z w.β,(r.bound_pos _ _ w.hz w.prev.pos).le,
    w.transfer d e u,t,w.target_price d e u hm h v⟩
  refine ⟨V,rfl,rfl,?_,rfl,rfl,rfl⟩
  funext U
  change (e.observable U + w.increment d) - V.increment = _
  rw [V.at_zero]
  exact add_sub_cancel_right _ _

theorem alone_price :
    ‖PairStep.Inherited.alone (w.step d)‖ ≤ (r.lead ρ m * units z w.F)^2 := by
  have t := e.full w.hz w.pos (r.threshold_one.trans w.floor) h (w.forward d e u v)
  have f := mul_pos (r.lead_pos w.pos hm) (units_pos w.hz w.fp)
  rw [PairStep.Inherited.alone,Continuation.exp_zero]
  change ‖w.means d 0 1 * w.means d 1 1‖ ≤ _
  have r0 := congrArg₂ (· * ·) (u.raw 0 1 (returns_one p)) (u.raw 1 1 (returns_one p))
  refine (congrArg norm r0.symm).trans_le ?_
  rw [norm_mul,_root_.sq]
  exact mul_le_mul ((t 0).2 _) ((t 1).2 _) (norm_nonneg _) f.le

#print axioms target_price
#print axioms assemble
#print axioms alone_price
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
