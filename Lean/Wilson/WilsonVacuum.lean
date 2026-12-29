import WilsonProfilePrice
import LoopTimeOS
/-!
# A one-dimensional vacuum compression preserving reflection positivity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Time
open scoped ComplexOrder
variable (C : Spatial N) (e : EvenBox N) (f : 1 ≤ β)

open YMCS.Marked
variable {A : Type} [Fintype A]


def vacuum (B : A → A → ℂ) : Option A → Option A → ℂ
  | some i, some j => B i j
  | _, _ => 1

lemma center {B : A → A → ℂ} (p : LinkRP.formPositive (vacuum B)) :
    LinkRP.formPositive (fun i j => B i j - 1) := by
  intro z
  let c : Option A → ℂ := fun i => i.elim (-(∑ j, z j)) z
  have h := p c
  simp only [Fintype.sum_option,c,vacuum,Option.elim_none,Option.elim_some,
    map_neg,map_sum,neg_mul,mul_neg,mul_one] at h
  refine h.trans_eq ?_
  rw [neg_neg,sum_neg_distrib,← mul_sum,add_neg_cancel,zero_add]
  apply sum_congr rfl
  intro i _
  simp only [mul_sub,mul_one,sum_sub_distrib,← mul_sum]
  ring

lemma rescale {B : A → A → ℂ} (p : LinkRP.formPositive B) (x : A → ℂ) :
    LinkRP.formPositive (fun i j => (x i * conj (x j)) * B i j) := by
  intro z
  refine (p (fun i => z i * x i)).trans_eq ?_
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [map_mul]
  ring

#print axioms vacuum
#print axioms center
#print axioms rescale
end YMCS.Torus.WilsonLoop.Profile
