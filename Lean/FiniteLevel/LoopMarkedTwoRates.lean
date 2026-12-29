import LoopMarkedGated
import LoopMarkedLog

/-!
# Independent prices for changing the background and changing the distinguished source
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Occurrence
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable {J Y : Type} [PseudoMetricSpace Y] {p : ι → Y} {q : J → Y} {σ : ℝ}
variable {V W U}
variable (A : Ribbon V p q σ) (B : Ribbon W p q σ) (C : Ribbon U p q σ)
variable [Fintype ι] [Countable α] [Countable β] [Countable γ]
    (s : Spare P) (rv : Row V P) (rw : Distributed W P) (ru : Target U P)


variable (R : β → Prop) (S : γ → Prop) (y k u : ℂ)
    (hy : ‖y‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hu : ‖u‖ ≤ 1)

def fork (v : γ → ℂ) (a : γ) := (if S a then u else k) * v a

omit [Countable γ] in
lemma fork_bound (v : γ → ℂ) (a : γ) (hk : ‖k‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖fork S k u v a‖ ≤ ‖v a‖ := by
  unfold fork
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by split <;> assumption)

def double := mix A.weight (gate R y B.weight) (fork S k u C.weight)

def secondFlag (a : (α ⊕ β) ⊕ γ) : Prop :=
  sum3 (fun _ => False) R (fun _ => False) a

omit [LinearOrder ι] [Fintype ι] [Countable α] [Countable β] [Countable γ] in
lemma double_join :
    gate (secondFlag R) y (double A B C R S 1 k u) = double A B C R S y k u := by
  funext i
  rcases i with (a|a)|a <;> simp [gate,double,mix,secondFlag,sum3]

omit [LinearOrder ι] [Fintype ι] [Countable α] [Countable β] [Countable γ] in
lemma double_off :
    double A B C R S y 0 0 = multiplyTarget A.weight (gate R y B.weight) C.weight 0 := by
  funext i
  rcases i with (a|a)|a
  · rfl
  · rfl
  simp [double,mix,fork,multiplyTarget]

omit [LinearOrder ι] [Fintype ι] [Countable α] [Countable β] [Countable γ] in
lemma double_eval (x : J → ℂ) :
    TaylorLog.decorate (sum3 A.low B.low C.low) x (double A B C R S y k u) =
      multiplyTarget (A.eval x) (gate R y (B.eval x)) (fork S k u (C.eval x)) 1 := by
  funext i
  rcases i with (a|a)|a
  · rfl
  · exact mul_left_comm _ _ _
  · simp [multiplyTarget,double,fork,mix,TaylorLog.decorate,Ribbon.eval,sum3,mul_left_comm]

omit [LinearOrder ι] [Fintype ι] [Countable α] [Countable β] [Countable γ] in
lemma double_cost (hy : ‖y‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hu : ‖u‖ ≤ 1) (i : (α ⊕ β) ⊕ γ) :
    ‖double A B C R S y k u i‖ * Real.exp (σ * sum3 A.D B.D C.D i) ≤ 1 := by
  rcases i with (a|a)|a
  · exact A.paid _
  · exact (mul_le_mul_of_nonneg_right (gate_bound R y B.weight hy a)
      (Real.exp_pos _).le).trans (B.paid _)
  exact (mul_le_mul_of_nonneg_right (fork_bound S k u C.weight a hk hu)
    (Real.exp_pos _).le).trans (C.paid _)

#print axioms fork_bound
#print axioms double_join
#print axioms double_off
#print axioms double_eval
#print axioms double_cost
end YMCS.Torus.WilsonLoop.Marked
