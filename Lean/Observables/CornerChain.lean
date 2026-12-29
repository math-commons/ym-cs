import CornerTape

/-!
# Sewing an arbitrary alternating row for a complex strip amplitude
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



variable {D : Gate (model p j h) I} {A : Mat I} {q : Interior N r → ℂ}

def duo (q : Interior N r → ℂ) (a : Interior N n) (i : ℕ) :=
  q (crop r a (2*i*(r+1))) * conj (q (mirror (crop r a ((2*i+1)*(r+1)))))

lemma earlier (e : n = m+1+t) (q : Interior N r → ℂ) (a : Interior N n)
    (p : 2*(i+1)*(r+1) ≤ m+1) : duo q (left e a) i = duo q a i := by
  have e₀ : 2*i*(r+1)+r ≤ m := by nlinarith
  have e₁ : (2*i+1)*(r+1)+r ≤ m := by nlinarith
  rw [duo,duo,match_left,cut_crop _ _ _ e₀,cut_crop _ _ _ e₁,zero_add,zero_add]

set_option maxHeartbeats 700000 in
theorem chain [DecidableEq I] (z : Encodes D (sides N) q A)
    (hi : 0 < i) (hn : n+1 = 2*i*(r+1)) :
    Encodes D (sides N) (fun a : Interior N n => ∏ j ∈ range i, duo q a j) ((Aᴴ*A)^i) := by
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    by_cases l : i = 0
    · subst i
      have e : n = r+1+r := by omega
      have u := Sewing.Encodes.multiply e z z.reverse
      simp only [pow_one,prod_range_one,duo,match_left,match_right,mul_zero,zero_mul,
        zero_add,one_mul] at u ⊢
      exact u
    let m := 2*i*(r+1)-1
    have d : m+1 = 2*i*(r+1) := Nat.sub_add_cancel (by nlinarith [show 0 < i by omega])
    have v := ih (by omega) d
    have e : n = m+1+(r+1+r) := by nlinarith
    have k := Sewing.Encodes.multiply e v (Sewing.Encodes.multiply rfl z z.reverse)
    rw [pow_succ']
    refine Eq.mp (congrArg (fun x => Encodes D (sides N) x _) ?_) k
    funext a
    rw [prod_range_succ]
    congr 1
    · refine prod_congr rfl fun j w => earlier e q a ?_
      rw [d]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mem_range.mp w))
    simp only [duo,match_right,match_left]
    rw [cut_crop _ _ _ (by omega),cut_crop _ _ _ (by omega)]
    simp only [add_zero,d,add_mul,one_mul]

#print axioms earlier
#print axioms chain

end YMCS.Marked.Corner
