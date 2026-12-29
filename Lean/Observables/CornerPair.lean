import CornerCombo

/-!
# Reflect and concatenate finite sums with the correct parity factors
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

def negateAxis (d : Axis) (y : Period) (i : Axis) : ℝ := if i=d then -y i else y i

def reverseTick (d : Axis) (y : Axis → ℤ) (i : Axis) := if i=d then -y i-1 else y i

def pairPlan (d : Axis) (P : Plan m) (Q : Plan n) : Plan (m+n) :=
  ⟨Fin.append P.labels Q.labels,Fin.append P.pos (negateAxis d ∘ Q.pos)⟩

def signAt (d : Axis) (P : Plan m) := ∏ j, parity d (P.labels j)

def Batch.duo (B : Batch I) (d : Axis) : Batch (I × I) where
  width i := B.width i.1 + B.width i.2
  plan i := pairPlan d (B.plan i.1) (B.plan i.2)
  coeff i := B.coeff i.1 * conj (B.coeff i.2) * signAt d (B.plan i.2)

def Batch.duoSites (B : Batch I) (X : B.Sites) (d : Axis) : (B.duo d).Sites :=
  fun i => Fin.append (X i.1) (reverseTick d ∘ X i.2)

omit [Fintype I] in
lemma Batch.duo_nodes (B : Batch I) (X : B.Sites) (N : Shape) (d : Axis) (i j : I)
    (k : Fin (B.width j)) :
    (B.duo d).nodes (B.duoSites X d) N (i,j) (Fin.natAdd (B.width i) k) =
      mirrorSite d (B.nodes X N j k) := by
  funext a
  rw [pointwise]
  by_cases e : a=d <;> simp [nodes,duoSites,reverseTick,e]

omit [Fintype I] in
lemma Batch.duo_entry (B : Batch I) (X : B.Sites) (d : Axis) (i j : I)
    (w : Mesh 1) (l : ℕ) (A : Field N) :
    (B.coeff i * entry w l (B.plan i) (B.nodes X N i) A) *
      conj (B.coeff j * entry w l (B.plan j) (B.nodes X N j) (mirrorField d A)) =
    (B.duo d).coeff (i,j) * entry w l ((B.duo d).plan (i,j))
      ((B.duo d).nodes (B.duoSites X d) N (i,j)) A := by
  have g : entry w l ((B.duo d).plan (i,j)) ((B.duo d).nodes (B.duoSites X d) N (i,j)) A =
      entry w l (B.plan i) (B.nodes X N i) A *
      entry w l (B.plan j) (mirrorSite d ∘ B.nodes X N j) A := by
    rw [entry]
    change (∏ k : Fin (B.width i+B.width j), _) = _
    rw [Fin.prod_univ_add]
    refine congrArg₂ (· * ·) (prod_congr rfl fun k _ => ?_) (prod_congr rfl fun k _ => ?_)
    · have a : (B.duo d).nodes (B.duoSites X d) N (i,j) (Fin.castAdd (B.width j) k) =
          B.nodes X N i k := by funext v; simp [nodes,duoSites]
      rw [a]
      simp [duo,pairPlan]
    rw [duo_nodes]
    simp [duo,pairPlan]
  rw [g,map_mul]
  simp only [entry,map_prod,field_flip,prod_mul_distrib,duo,signAt,Function.comp_apply]
  ring

#print axioms Batch.duo_nodes
#print axioms Batch.duo_entry

end YMCS.Marked.Corner.Clover
