import LoopMarkedInherited

/-!
# Combining scaled families while retaining every local and rooted budget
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

variable [Fintype J]
    (anchor : I → Site (fine l M))


variable (src : ExactSource s E t b ε δ G)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))
variable (H₁ : Fin j → Series K) (q₁ : Fin j → Site (fine l M)) (y : ℝ)

def families := Fin.append F (fun j => y • H₁ j)

lemma families_sum :
    (∑ i, families F H₁ y i) = (∑ i, F i) + y • ∑ i, H₁ i := by
  simp only [families,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Finset.smul_sum]

lemma demand_scale (x : Free l M) :
    demand hσ a (fun i => y • F i) q x = |y| * demand hσ a F q x := by
  simp only [demand,scaleCost,mul_sum,mul_left_comm]

lemma demand_nn (x : Free l M) : 0 ≤ demand hσ a F q x :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (SpatialCost.nonneg _ _)

lemma families_demand (ty : 0 ≤ y) (hy : y ≤ 1) (x : Free l M) :
    demand hσ a (families F H₁ y) (Fin.append q q₁) x ≤
      demand hσ a F q x + demand hσ a H₁ q₁ x := by
  rw [families,split_demand,demand_scale,abs_of_nonneg ty]
  exact add_le_add le_rfl (mul_le_of_le_one_left (demand_nn _ _ _ _ _) hy)

lemma allowance_add {T : Series K} (ty : 0 ≤ y) :
    allowance hσ a (R + y • T) o s ≤ allowance hσ a R o s + y * allowance hσ a T o s := by
  have z := zero_lt_one.trans_le (quota_one (s:=s))
  have h := addCost (incoming hσ a o) R (y • T)
  rw [scaleCost,abs_of_nonneg ty] at h
  unfold allowance
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) z.le).trans_eq ?_
  ring

lemma families_allowance (ty : 0 ≤ y) (i : I)
    (h₀ : 2 * allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (h₁ : 2 * y * allowance hσ a (rootInput H₁ B i) (anchor i) s ≤ 1) :
    allowance hσ a (rootInput (families F H₁ y) B i) (anchor i) s ≤ 1 := by
  rw [rootInput,families_sum,touch_linear]
  unfold rootInput at h₀ h₁
  exact (allowance_add _ _ _ _ _ ty).trans (by linarith)

#print axioms families_sum
#print axioms demand_scale
#print axioms demand_nn
#print axioms families_demand
#print axioms allowance_add
#print axioms families_allowance
end YMCS.Torus.WilsonLoop.Marked
