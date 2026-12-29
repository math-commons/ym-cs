import LoopMarkedWilson
/-!
# An angular occurrence pays one improvement, with unit cost for any number of other tags
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
namespace Discount
variable {X Y Z I : Type} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
    (p : J → Y) {r : ℝ} (hr : 0 ≤ r) (q : X → Z) {μ γ : ℝ} (hm : 0 ≤ μ)
    (U : Set Z) (π : Z → Y) (F : Series X) (T : X → Series J)
    (A : Set X)
    (hπ : ∀ x y, r * dist (π x) (π y) ≤ μ * dist x y)
    (ht : ∀ i, cost (w p hr {π (q i)}) (T i) ≤ 1)
    (low : ∀ i ∈ A, cost (w p hr {π (q i)}) (T i) ≤ γ)
    (off : cut A F = 0) (hg : 0 ≤ γ)

lemma term (b : I → Y) (V : Set Y) (D : I → Series J) (c : ℂ) (s : Finset I)
    (h : ∀ i ∈ s, b i ∈ V) (u : ∀ i ∈ s, cost (w p hr {b i}) (D i) ≤ 1)
    (i : I) (hi : i ∈ s) (g : cost (w p hr {b i}) (D i) ≤ γ) :
    cost (w p hr V) (atom 0 c * ∏ j ∈ s, D j) ≤ Real.exp (r * Metric.diam V) * ‖c‖ * γ := by
  rw [← prod_erase_mul _ D hi,← mul_assoc]
  exact (RowSubstitution.attach p hr (h i hi) _ _).trans (mul_le_mul
    (RowSubstitution.term p hr V b D c (s.erase i)
      (fun j hj => h j (mem_of_mem_erase hj)) (fun j hj => u j (mem_of_mem_erase hj)))
    g (nonneg _ _) (by positivity))

include off in
lemma witness (k : X →₀ ℕ) (hk : entry k F ≠ 0) :
    ∃ i ∈ slots k, i.1 ∈ A := by
  have e : ¬ misses A k := by
    intro u
    have z := congrArg (entry k) off
    rw [cut,retain_entry,if_pos u,show entry k (0 : Series X) = 0 from map_zero (projection _)] at z
    exact hk z
  unfold misses at e
  push Not at e
  obtain ⟨i,hi,k₁⟩ := e
  exact ⟨⟨i,0⟩,mem_sigma.mpr ⟨hi,mem_range.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))⟩,k₁⟩

include hπ ht low off hm in
lemma piece (k : X →₀ ℕ) :
    cost (w p hr (π '' U)) (AbsoluteComposition.block F T k) ≤
      (w q hm U).val k * ‖entry k F‖ * γ := by
  by_cases e : entry k F = 0
  · simp only [AbsoluteComposition.block,e,show atom (0:J →₀ ℕ) 0 = 0 by
      simp [atom],zero_mul,zeroCost,norm_zero,mul_zero,le_refl]
  obtain ⟨i,u,z⟩ := witness _ _ off k e
  let V := U ∪ q '' (k.support : Set X)
  have g := RowSubstitution.shrink hr π V (γ:=0)
    (fun x y => by simpa using hπ x y) hm
  rw [zero_mul,add_zero] at g
  refine (forget p hr (Set.image_mono (f:=π) (Set.subset_union_left
    (s:=U) (t:=q '' (k.support : Set X)))) _).trans ?_
  refine (term p hr (fun j : Σ _ : X, ℕ => π (q j.1)) (π '' V)
    (fun j => T j.1) (entry k F) (slots k) (fun j hj => Set.mem_image_of_mem _
      (Or.inr ⟨j.1,(mem_sigma.mp hj).1,rfl⟩)) (fun j _ => ht _) i u (low i.1 z)).trans ?_
  have h := le_trans (nonneg _ _) (low i.1 z)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr g) (norm_nonneg _)) h

#print axioms term
#print axioms witness
#print axioms piece
end Discount
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

