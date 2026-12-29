import LoopMarkedPull

/-!
# Exact removal of the stationary argument without shrinking external variables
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
open YMCS.Evaluation

def still (B : TwoFields.Mixed l M J) := B - TwoFields.strip 0 B

theorem still_cost (B : TwoFields.Mixed l M J) (w : Weight (TwoFields.Key l M J)) :
    cost w (still B) ≤ cost w B := by
  apply (SpatialCost.converges _ _).tsum_le_tsum _ (SpatialCost.converges _ _)
  intro j
  apply mul_le_mul_of_nonneg_left _ (SpatialCost.pos _ _)
  have z : entry j (still B) = entry j B - entry j (TwoFields.strip 0 B) :=
    map_sub (projection j) B (TwoFields.strip 0 B)
  rw [z,TwoFields.strip_coeff]
  split <;> simp

theorem still_value (B : TwoFields.Mixed l M J)
    (z : Slot l M → ℝ) (x : J → ℂ) (hz : ∀ i, |z i| ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1) :
    evaluate (TwoFields.point z x hz hx) (still B) =
      evaluate (TwoFields.point 0 x (by simp) hx) B := by
  rw [still,map_sub,TwoFields.point,TwoFields.read_strip z x hz hx,sub_sub_cancel]
  rfl

def Allows (ξ : ℝ) : Prop :=
  ∀ i, (TwoFields.strip 0 (S i) = 0 ∧
        cost (w (TwoFields.mark p) (angleRate l hσ) {a i}) (S i) ≤ 1) ∨
       (cost (w (TwoFields.mark p) (angleRate l hσ) {a i}) (S i) ≤ 1/2 ∧
        cost (w (TwoFields.mark p) (angleRate l hσ) {a i}) (TwoFields.strip 0 (S i)) ≤ ξ)

theorem Allows.eligible (h : 0 ≤ ξ) (w : Allows p hσ a S ξ) :
    InputBudget p hσ a S (still ∘ S) (2*ξ) := by
  apply Budget.of_unchanged _ _ _ _ _ _ h
  intro i
  rcases w i with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨by simp [still,a],b⟩
  exact Or.inr ⟨a,(still_cost _ _).trans (a.trans (by norm_num)),by
    simpa only [Function.comp_apply,still,sub_sub_cancel] using b⟩

theorem Allows.unit (w : Allows p hσ a S ξ) (i : K) :
    cost (RowSubstitution.w (TwoFields.mark p) (angleRate l hσ) {a i}) (S i) ≤ 1 := by
  rcases w i with h|h
  exact h.2
  exact h.1.trans (by norm_num)

theorem subst_still (w : Allows p hσ a S ξ)
    (z : Slot l M → ℝ) (x : J → ℂ) (hz : ∀ i, |z i| ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1) :
    evaluate (TwoFields.point z x hz hx) (subst R (still ∘ S)) =
      evaluate (TwoFields.point 0 x (by simp) hx) (subst R S) := by
  let v := TwoFields.point (0 : Slot l M → ℝ) x (by simp) hx
  let y := fun i => evaluate v (S i)
  have hy (i) : ‖y i‖ ≤ 1 := (contract v (S i)).trans
    ((boundNorm _ _).trans (w.unit p hσ a S i))
  have b := AbsoluteComposition.eval (TwoFields.mark p) (angleRate l hσ) Set.univ a R S
    (fun _ => Set.mem_univ _) (w.unit p hσ a S) v (Occurrence.character y hy)
    (fun i => (Occurrence.point y hy i).symm)
  refine Eq.trans ?_ b.symm
  apply AbsoluteComposition.eval (TwoFields.mark p) (angleRate l hσ) Set.univ a R _
    (fun _ => Set.mem_univ _) (fun i => (still_cost (S i) _).trans (w.unit p hσ a S i))
  exact fun i => (still_value (S i) z x hz hx).trans (Occurrence.point y hy i).symm

#print axioms still_cost
#print axioms still_value
#print axioms Allows.eligible
#print axioms Allows.unit
#print axioms subst_still
end YMCS.Torus.WilsonLoop.Marked
