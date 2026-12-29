import CloverShellRatioMoment
import CloverShellShiftLevel
/-! Partial sums over a chosen set of translates, with no requirement of uniform spacing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}

def windowSum (A : Finset (Site N)) (f : Field N → ℂ) :=
  fun U => ∑ v ∈ A, push v f U

lemma window_cont (A : Finset (Site N)) (b : Continuous f) : Continuous (windowSum A f) :=
  continuous_finsetSum _ fun v _ => push_cont v b

lemma window_avg (β : ℝ) (k : ℤ) (A : Finset (Site N)) (b : Continuous f) :
    expectation β k (windowSum A f) = (A.card:ℂ) * expectation β k f := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [windowSum,expectation]
  | @insert v A hv ih =>
    have h : windowSum (insert v A) f = fun U => push v f U - (-(windowSum A f U)) := by
      funext U
      simp [windowSum,sum_insert hv]
    have y : expectation β k (fun U => -(windowSum A f U)) = -expectation β k (windowSum A f) := by
      simp only [expectation,mul_neg,integral_neg,neg_div]
    rw [h,avg_sub (push_cont v b) (show Continuous (fun U => -(windowSum A f U)) from
      (window_cont A b).neg),y,ih,push_avg β k v b,card_insert_of_notMem hv]
    push_cast
    ring

lemma push_pair (β : ℝ) (b : Continuous f) (u v : Site N) :
    pairing β (push u f) (push v f) = pairing β (push (u-v) f) f := by
  have c : Continuous (fun U => push (u-v) f U * conj (f U)) := (push_cont _ b).mul b.star
  have d := push_avg β 0 v c
  change pairing β (push v (push (u-v) f)) (push v f) = _ at d
  rwa [push_twice,sub_add_cancel] at d

end YMCS.Marked.Shell
end
