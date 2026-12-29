import LoopMarkedOverlap

/-!
# Shared and separate occurrence budgets for the two-slot comparison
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

variable
    (anchor : I → Site (fine l M))


variable (src : ExactSource s E t b ε δ G)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))

lemma normalized_demand {R : Series K}
    (k : Real.exp 8 * cost (incoming hσ a o) R ≤ quota s / 4) (x : Free l M) :
    demand hσ a (fun _ : Fin 1 => R) (fun _ => o) x ≤ quota s / 4 := by
  rw [demand,Fin.sum_univ_one]
  refine le_trans ?_ k
  apply mul_le_mul_of_nonneg_right _ (SpatialCost.nonneg _ _)
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg hσ (dist_nonneg (x:=Slice.anchor l M x) (y:=scaledSite l o))
  linarith

lemma cut_allowance (J₀ : Set K) :
    allowance hσ a (cut J₀ R) o s ≤ allowance hσ a R o s := by
  unfold allowance
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (retain_price _ _ _)
    (by positivity)) (zero_le_one.trans quota_one)

lemma touch_allowance (J₀ : Set K) :
    allowance hσ a (touch J₀ R) o s ≤ allowance hσ a R o s := by
  unfold allowance
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (touch_cost _ _ _)
    (by positivity)) (zero_le_one.trans quota_one)

def single (s : Scale l m H) (i : I) := allowance hσ a (rootInput F B i) (anchor i) s

def shared (s : Scale l m H) (i j : I) :=
  allowance hσ a (touch (B j) (rootInput F B i)) (anchor i) s

def overlapPrice (s : Scale l m H) (ε δ : ℝ) (i j : I) :=
  (2 * shared hσ a F B anchor s i j + 4 * single hσ a F B anchor s i *
    single hσ a F B anchor s j) * (1048576*ε/δ)^2

lemma overlap_discount (i j : I) :
    discountPrice hσ a (anchor i) (2 * single hσ a F B anchor s j) 1
        (cut (B j) (rootInput F B i)) (touch (B j) (rootInput F B i)) s ε δ ≤
      overlapPrice hσ a F B anchor s ε δ i j := by
  unfold discountPrice overlapPrice shared single
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_one]
  refine add_le_add le_rfl ?_
  have h := mul_le_mul_of_nonneg_left
    (cut_allowance (s:=s) hσ a (rootInput F B i) (anchor i) (B j))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (allowance_nn (s:=s) hσ a (rootInput F B j) (anchor j))))
  exact h.trans_eq (by ring)

#print axioms normalized_demand
#print axioms cut_allowance
#print axioms touch_allowance
#print axioms overlap_discount
end YMCS.Torus.WilsonLoop.Marked
