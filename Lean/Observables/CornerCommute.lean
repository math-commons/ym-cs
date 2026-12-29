import CornerProduct

/-!
# Commutation of distinct spatial and temporal placements on finite sums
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

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}

lemma pair_move (a : Plan m) (b : Plan n) (v : d ≠ e) (t : ℝ) :
    pairPlan d (InfiniteBox.shift a (axis e t)) (InfiniteBox.shift b (axis e t)) =
      InfiniteBox.shift (pairPlan d a b) (axis e t) := by
  unfold pairPlan InfiniteBox.shift
  congr 1
  funext j k
  induction j using Fin.addCases
  · simp
  by_cases h : k=d
  · subst k; simp [negateAxis,axis,v]
  simp [negateAxis,h]

lemma pair_mirror (a : Plan m) (b : Plan n) (d e : Axis) :
    mirrorPlan e (pairPlan d a b) =
      pairPlan d (mirrorPlan e a) (mirrorPlan e b) := by
  unfold mirrorPlan pairPlan
  congr 1
  funext j k
  induction j using Fin.addCases
  · simp
  simp only [Fin.append_right,Function.comp_apply,negateAxis]
  split_ifs <;> rfl

lemma sign_pair (a : Plan m) (b : Plan n) (d e : Axis) :
    signAt e (pairPlan d a b) = signAt e a * signAt e b := by
  simp [signAt,pairPlan,Fin.prod_univ_add]

lemma sign_conj (a : Plan m) (d : Axis) : conj (signAt d a) = signAt d a := by
  rw [signAt,map_prod]
  exact prod_congr rfl fun i _ => by unfold parity; split <;> simp

lemma sign_shift (a : Plan m) (d : Axis) (u : Period) :
    signAt d (InfiniteBox.shift a u) = signAt d a := rfl

omit [Fintype I] in
lemma Batch.duo_slide (B : Batch I) (v : d ≠ e) (t : ℝ) :
    (B.slide (axis e t)).duo d = (B.duo d).slide (axis e t) := by
  simp only [duo,slide,pair_move _ _ v,sign_shift]

omit [Fintype I] in
lemma Batch.duo_back (B : Batch I) (d e : Axis) :
    (B.duo d).back e = (B.back e).duo d := by
  simp only [duo,back,pair_mirror,sign_pair,map_mul,sign_conj]
  congr 1
  funext i
  rw [show signAt d (mirrorPlan e (B.plan i.2)) = signAt d (B.plan i.2) from rfl]
  ring

omit [Fintype I] in
lemma Batch.back_slide (B : Batch I) (v : d ≠ e) (t : ℝ) :
    (B.slide (axis e t)).back d = (B.back d).slide (axis e t) := by
  simp only [back,slide,sign_shift]
  congr 1
  funext i
  unfold mirrorPlan InfiniteBox.shift
  congr 1
  funext j k
  by_cases h : k=d
  · subst k; simp [negateAxis,axis,v]
  simp [negateAxis,h]

#print axioms pair_move
#print axioms pair_mirror
#print axioms sign_pair
#print axioms sign_conj
#print axioms sign_shift
#print axioms Batch.duo_slide
#print axioms Batch.duo_back
#print axioms Batch.back_slide

end YMCS.Marked.Corner.Clover
