import LoopMarkedMass

/-!
# Exact denominator when all external slots have been deleted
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
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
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

lemma unionAt_insert (s : Finset I) (i : I) :
    unionAt A (insert i s) = A i ∪ unionAt A s := by
  ext j
  simp [unionAt]

lemma mask_empty (x : J → ℂ) : mask (unionAt A ∅) x = x := by
  funext j
  simp [mask,unionAt]

lemma row_hide (co : Coordinated S A B) (y : Finset I)
    (v : Slot l M → ℝ) (x : J → ℂ) :
    rowAt S v (mask (unionAt A y) x) = mask (unionAt B y) (rowAt S v x) := by
  induction y using Finset.induction_on generalizing x with
  | empty => rw [mask_empty,mask_empty]
  | insert i y _ ih =>
    rw [unionAt_insert,unionAt_insert,mask_union,mask_union,ih,co i]

lemma hide_value (co : Coordinated S A B) (y : Finset I)
    (free : cut (unionAt B y) R = 0)
    (v : Slot l M → ℝ) (x : J → ℂ) :
    increment S v (mask (unionAt A y) x) R = 0 := by
  rw [increment,row_hide S A B co,row_hide S A B co,← ev_cut,← ev_cut,free]
  have h (w : K → ℂ) : ev w 0 = 0 := by
    have a (n : K →₀ ℕ) : entry n (0 : Series K) = 0 := map_zero (projection n)
    simp [ev,a]
  rw [h,h,sub_self]

theorem unmarked_mass (co : Coordinated S A B) (y : Finset I) (free : cut (unionAt B y) R = 0)
    (r : Here E e t b) :
    markMass e S R s G ε δ (hideAt e A z y r) =
      partition (δ/ε) (signedPacket r.form G ε (δ/ε)) := by
  apply congrArg (partition (δ/ε))
  funext X
  unfold loaded hideAt
  simp [hide_value S R A B co y free]

theorem apart_local (i : I) (x : Free l M) :
    demand hσ a (apart F B i) q x ≤ demand hσ a F q x := by
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (retain_price _ _ _) (Real.exp_pos _).le

#print axioms row_hide
#print axioms hide_value
#print axioms unmarked_mass
#print axioms apart_local
end YMCS.Torus.WilsonLoop.Marked
