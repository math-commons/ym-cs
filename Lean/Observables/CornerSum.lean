import CornerDouble

/-!
# Finite clover combinations with separate lengths and placements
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

lemma expect_sum (β : ℝ) (l : ℕ) (c : I → ℂ) (F : I → Field N → ℂ)
    (h : ∀ i, Continuous (F i)) :
    expectation β l (fun A => ∑ i, c i * F i A) =
      ∑ i, c i * expectation β l (F i) := by
  simp only [expectation,mul_sum]
  rw [integral_finsetSum,sum_div]
  · refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_left_comm (density _ _ _) (c i)]
    rw [integral_const_mul,mul_div_assoc]
  intro i _
  exact ((density_continuous β l).mul (continuous_const.mul
    (h i))).integrable_of_hasCompactSupport (.of_compactSpace _)

structure Batch (I : Type) where
  width : I → ℕ
  plan (i : I) : Plan (width i)
  coeff : I → ℂ

abbrev Batch.Sites (B : Batch I) := ∀ i, Fin (B.width i) → Axis → ℤ

def Batch.nodes (B : Batch I) (X : B.Sites) (N : Shape) (i : I) (j : Fin (B.width i)) : Site N :=
  fun d => (X i j d : ℤ)

def Batch.read (B : Batch I) (X : B.Sites) (N : Shape) (w : Mesh 1) (l : ℕ) (A : Field N) :=
  ∑ i, B.coeff i * entry w l (B.plan i) (B.nodes X N i) A

def Batch.measure (B : Batch I) (X : B.Sites) (N : Shape) (w : Mesh 1) (l : ℕ) :=
  ∑ i, B.coeff i * Torus.moment w.a (beta 1 w.a) l w.ref (B.plan i).labels (B.nodes X N i)

lemma Batch.read_eq (B : Batch I) (X : B.Sites) (N : Shape) (w : Mesh 1) (l : ℕ) :
    expectation (beta 1 w.a) l (B.read X N w l) = B.measure X N w l :=
  expect_sum _ _ B.coeff (fun i => entry w l (B.plan i) (B.nodes X N i))
    (fun _ => entry_cont ..)

#print axioms expect_sum
#print axioms Batch.read_eq

end YMCS.Marked.Corner.Clover
