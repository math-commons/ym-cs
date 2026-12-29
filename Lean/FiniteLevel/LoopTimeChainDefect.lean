import LoopTimeChainFactors
/-!
# An infinitesimal shift squared fixes every strictly positive delay
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Chains
open Corridor

variable {R : Kernel l u C} {ω : Chain u → E}

namespace System
variable (A : System R ω)
include A

variable [CompleteSpace E]

def loss (s : Delay u) (x : E) := ‖x‖^2 - ‖A.T s x‖^2

omit [CompleteSpace E] in
lemma loss_nonneg (s : Delay u) (x : E) : 0 ≤ A.loss s x :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (A.time_norm s x) _)

lemma telescoping (s : Delay u) (x : E) :
    A.loss s x - A.loss s (A.T s x) = ‖x - A.T s (A.T s x)‖^2 := by
  rw [loss,loss,norm_sub_sq (𝕜:=ℂ),← A.symmetric,
    inner_self_eq_norm_sq]
  ring

lemma power_bound (s : Delay u) (x : E) (n : ℕ) :
    ((n:ℝ)+1) * A.loss s ((A.T s ^ n) x) ≤ ‖x‖^2 := by
  induction n generalizing x with
  | zero =>
    change ((↑(0:ℕ):ℝ)+1) * A.loss s x ≤ _
    rw [loss,Nat.cast_zero,zero_add,one_mul]
    exact sub_le_self _ (sq_nonneg _)
  | succ n h =>
    have d : A.loss s ((A.T s ^ n.succ) x) ≤ A.loss s x := by
      clear h
      generalize n.succ = m
      induction m with
      | zero => exact le_rfl
      | succ m p =>
        rw [pow_succ']
        refine le_trans ?_ p
        exact sub_nonneg.mp ((A.telescoping s _).trans_ge (sq_nonneg _))
    have b := h (A.T s x)
    rw [pow_succ] at d ⊢
    change A.loss s ((A.T s ^ n) (A.T s x)) ≤ _ at d
    rw [loss] at d
    change ((↑n.succ:ℝ)+1) * A.loss s ((A.T s ^ n) (A.T s x)) ≤ _
    rw [Nat.cast_succ]
    unfold loss at *
    linarith only [b,d]

lemma zero_loss {s t : Delay u} (p : s.date = 0) (q : 0 < t.date) (x : E) :
    A.loss s (A.T t x) = 0 := by
  apply le_antisymm _ (A.loss_nonneg _ _)
  by_contra! h
  obtain ⟨n,r⟩ := exists_nat_gt (‖x‖^2 / A.loss s (A.T t x))
  have b := (div_lt_iff₀ h).mp r
  obtain ⟨d,y⟩ := A.factor p q n
  have k := (A.power_bound s (A.T d x) n).trans (pow_le_pow_left₀ (norm_nonneg _) (A.time_norm d x) 2)
  have g : A.T t x = (A.T s ^ n) (A.T d x) := by rw [y];rfl
  rw [← g] at k
  linarith only [h,b,k]

theorem fixed_two {s t : Delay u} (p : s.date = 0) (q : 0 < t.date) (x : E) :
    A.T s (A.T s (A.T t x)) = A.T t x := by
  have k := A.telescoping s (A.T t x)
  rw [A.zero_loss p q] at k
  have d := A.loss_nonneg s (A.T s (A.T t x))
  have e : ‖A.T t x - A.T s (A.T s (A.T t x))‖^2 = 0 :=
    le_antisymm (by linarith only [k,d]) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))).symm

end System

end Chains
end Mixed

#print axioms Mixed.Chains.System.loss_nonneg
#print axioms Mixed.Chains.System.telescoping
#print axioms Mixed.Chains.System.power_bound
#print axioms Mixed.Chains.System.zero_loss
#print axioms Mixed.Chains.System.fixed_two

end YMCS.Torus.WilsonLoop.Time
