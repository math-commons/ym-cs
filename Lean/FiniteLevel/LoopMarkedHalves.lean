import LoopMarkedSwing

/-!
# Splitting the background and target into two separately scaled groups
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n j : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)


variable (K₁ : Fin j → Series K) (R₁ : Fin n → Prop) (R₂ : Fin j → Prop)
    (y k z₁ : ℝ) (src : ExactSource s E t b ε δ G) (w : UnitRows p hσ a S)
variable (q₁ : Fin j → Site (fine l M)) (R₀ R₁' : Series K)

def latter (n j : ℕ) (i : Fin (n+j)) : Prop := n ≤ i.val

lemma split_sum : scaledSum (Fin.append F K₁) (latter n j) y k =
    k • ∑ i, F i + y • ∑ i, K₁ i := by
  rw [scaledSum,Fin.sum_univ_add,Finset.smul_sum,Finset.smul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [blend,Fin.append_left,if_neg]
    exact not_le.mpr i.isLt
  apply sum_congr rfl
  intro i _
  rw [blend,Fin.append_right,if_pos]
  exact Nat.le_add_right _ _

lemma split_demand (x : Free l M) :
    demand hσ a (Fin.append F K₁) (Fin.append q q₁) x =
      demand hσ a F q x + demand hσ a K₁ q₁ x := by
  simp only [demand,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

def pair := Fin.append (fun _ : Fin 1 => R₀) (fun _ : Fin 1 => R₁')

lemma pair_sum : scaledSum (pair R₀ R₁') (latter 1 1) y k = k • R₀ + y • R₁' := by
  rw [pair,split_sum]
  simp

lemma pair_cost : (∑ i, cost (incoming hσ a o) (pair R₀ R₁' i)) =
    cost (incoming hσ a o) R₀ + cost (incoming hσ a o) R₁' := by
  rw [pair,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  simp

#print axioms split_sum
#print axioms split_demand
#print axioms pair_sum
#print axioms pair_cost
end YMCS.Torus.WilsonLoop.Marked
