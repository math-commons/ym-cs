import FlagHistory
import MirrorSlice
/-!
# Removing the logarithm in a spatial edit using an exponential weight
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
open LatticePaths Torus.Vacuum Bridge Torus.WilsonLoop.Average
open scoped Matrix.Norms.L2Operator
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N}

variable {t : Stamp N} {L : List (Layer N 2)}

namespace Sharp
open LocalDet Vacuum.Forest
variable {c D : ℝ} {A B : Layer N i}

def rate (β c : ℝ) := √(2/β) * exp c

lemma rate_nn (β c : ℝ) : 0 ≤ rate β c := mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le

lemma root_price (b : 0 < β) {x : ℝ} (h : 0 ≤ x) :
    √(2*x) ≤ √(2/β)*exp (β/2*x) := by
  refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity),
    sq,← Real.exp_add,show β/2*x + β/2*x = β*x by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  field_simp
  linarith

lemma control_edit (b : 0 < β) (z : Site N) (u : A.atSite i = z i) (v : B.atSite i = z i)
    (h : ∀ U, ‖A.fn U - B.fn U‖ ≤ √(2 * SiteCut.mark true (z,i) U)) :
    Controlled β i (A.fn - B.fn) {(z,i)} (√(2/β)) := by
  refine controlled (z:=z) ?_ (A.cont.sub B.cont) (by positivity) ?_ ?_
  · intro U V g
    rw [Pi.sub_apply,Pi.sub_apply,A.depends U V (fun x j q t => g x j (q.trans u) t),
      B.depends U V (fun x j q t => g x j (q.trans v) t)]
  · simp
  intro U
  rw [Pi.sub_apply,tilt,prod_singleton]
  exact (h U).trans (root_price b (mark_nn _ _ _))

theorem edit (o : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Funded N β k D c)
    (z : Site N) (u : A.atSite i = z i) (v : B.atSite i = z i)
    (h : ∀ U, ‖A.fn U - B.fn U‖ ≤ √(2 * SiteCut.mark true (z,i) U))
    (K : List (Layer N i)) :
    ‖expectation β k (Layer.eval (A::K)) - expectation β k (Layer.eval (B::K))‖ ≤
      rate β c := by
  have q := (control_edit (β:=β) (by linarith) z u v h).spectators K
  rw [split_expectation β k (Layer.continuous _) (Layer.continuous _)]
  have g := q.bound o p b w
  rw [card_singleton,pow_one,sub_mul] at g
  exact g

#print axioms root_price
#print axioms control_edit
#print axioms edit

end Sharp
end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
