import LoopMarkedStep

/-!
# Extending a series by unused variables without any loss of spatial price
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SpatialCost
open YMCS.Occurrence YMCS.Evaluation
variable {J K I : Type}

variable (f : J ↪ K) (F : Series J)

def rename (f : J ↪ K) (F : Series J) : Series K :=
  ∑' m, atom (Finsupp.embDomain f m) (entry m F)

lemma rename_sum :
    HasSum (fun m => atom (Finsupp.embDomain f m) (entry m F)) (rename f F) :=
  (Summable.of_norm_bounded (absolute F).1 (fun _ => (norm_atom _ _).le)).hasSum

lemma rename_entry (n : J →₀ ℕ) : entry (Finsupp.embDomain f n) (rename f F) = entry n F := by
  have h := (projection (Finsupp.embDomain f n)).hasSum (rename_sum f F)
  change HasSum (fun m => entry _ (atom _ (entry m F))) (entry _ (rename f F)) at h
  rw [← h.tsum_eq,tsum_eq_single n]
  · simp [readAtom]
  intro m hm
  simp [readAtom,hm]

lemma rename_none (n : K →₀ ℕ) (h : n ∉ Set.range (Finsupp.embDomain f)) :
    entry n (rename f F) = 0 := by
  have g := (projection n).hasSum (rename_sum f F)
  change HasSum (fun m => entry _ (atom _ (entry m F))) (entry _ (rename f F)) at g
  apply g.unique
  apply (hasSum_zero (α:=ℂ) (β:=J →₀ ℕ)).congr_fun
  intro m
  simp [readAtom,show Finsupp.embDomain f m ≠ n from fun e => h ⟨m,e⟩]

lemma rename_ev (x : K → ℂ) : ev x (rename f F) = ev (x ∘ f) F := by
  let g := fun m => Occurrence.power x m * entry m (rename f F)
  have h : Function.support g ⊆ Set.range (Finsupp.embDomain f) := by
    intro m hm
    by_contra y
    exact hm (by simp [g,rename_none f F m y])
  change ∑' m, g m = _
  rw [← (Finsupp.embDomain_injective f).tsum_eq h]
  apply tsum_congr
  intro m
  simp [g,rename_entry,Occurrence.power,Finsupp.prod_embDomain]

open YMCS.RowSubstitution
lemma rename_price {Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : J → Y) (q : K → Y) (e : ∀ i, q (f i) = p i)
    {σ : ℝ} (hσ : 0 ≤ σ) (U : Set Y) :
    cost (w q hσ U) (rename f F) ≤ cost (w p hσ U) F := by
  refine sumLimit _ (rename_sum f F) (SpatialCost.converges _ _).hasSum
    (fun i => mul_nonneg (pos _ _) (norm_nonneg _)) ?_
  intro m
  rw [atomCost]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hσ
  apply Metric.diam_mono _ (Set.toFinite _).isBounded
  rintro a (h|⟨j,hj,rfl⟩)
  · exact Or.inl h
  rw [Finsupp.support_embDomain] at hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  exact Or.inr ⟨i,hi,(e i).symm⟩

#print axioms rename_entry
#print axioms rename_none
#print axioms rename_ev
#print axioms rename_price
end YMCS.Torus.WilsonLoop.Marked
