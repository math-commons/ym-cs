import CornerFixed

/-!
# Separation of different clusters after successive link reflections
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

lemma neg_injective (d : Axis) : Function.Injective (negateAxis d) := by
  intro x y h
  funext i
  have a := congrFun h i
  by_cases v : i=d <;> simpa [negateAxis,v] using a

lemma pair_separate (ha : Function.Injective a.pos) (hb : Function.Injective b.pos)
    (p : ∀ j, 0 < a.pos j d) (q : ∀ j, 0 < b.pos j d) :
    Function.Injective (pairPlan d a b).pos := by
  have x (j k) : a.pos j ≠ negateAxis d (b.pos k) := by
    intro e
    have u := congrFun e d
    simp only [negateAxis,if_true] at u
    linarith [p j,q k]
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [pairPlan,Fin.append_left,Fin.append_right,Function.comp_apply]
  · exact fun e => congrArg _ (ha e)
  · exact fun e => (x _ _ e).elim
  · exact fun e => (x _ _ e.symm).elim
  exact fun e => congrArg _ (hb (neg_injective d e))

def Batch.Clean (B : Batch I) := ∀ i, Function.Injective (B.plan i).pos
def Batch.Above (B : Batch I) (d : Axis) := ∀ i j, 0 < (B.plan i).pos j d
def Batch.Positive (B : Batch I) := B.Clean ∧ ∀ d, B.Above d

omit [Fintype I] in
lemma Batch.Clean.duo (h : B.Clean) (p : B.Above d) : (B.duo d).Clean :=
  fun _ => pair_separate (h _) (h _) (p _) (p _)

omit [Fintype I] in
lemma Batch.Above.duo (h : B.Above d) (a : d ≠ e) : (B.duo e).Above d := by
  intro i j
  change Fin (B.width i.1+B.width i.2) at j
  induction j using Fin.addCases with
  | left j => simpa only [Batch.duo,pairPlan,Fin.append_left] using h i.1 j
  | right j =>
    simpa only [Batch.duo,pairPlan,Fin.append_right,Function.comp_apply,negateAxis,a,if_false]
      using h i.2 j

omit [Fintype I] in
lemma Batch.Positive.four (h : B.Positive) : B.four.Clean ∧ B.four.Above 2 :=
  ⟨(h.1.duo (h.2 0)).duo ((h.2 1).duo (by decide)),((h.2 2).duo (by decide)).duo (by decide)⟩

omit [Fintype I] in
lemma Batch.Positive.eight (h : B.Positive) : B.eight.Clean := h.four.1.duo h.four.2

#print axioms neg_injective
#print axioms pair_separate
#print axioms Batch.Clean.duo
#print axioms Batch.Above.duo
#print axioms Batch.Positive.four
#print axioms Batch.Positive.eight

end YMCS.Marked.Corner.Clover
