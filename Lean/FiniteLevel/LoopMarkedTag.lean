import LoopMarkedRename

/-!
# Independent tags do not consume the high row or affect its cutoff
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

open YMCS.MeanSeries
open ScoreRows.Propagation.Assembly.Moving
variable {U : Type}

def includeLow (J U : Type) : J ↪ J ⊕ U := ⟨Sum.inl,Sum.inl_injective⟩

def enlarge (l : ℕ+) (M : Shape) (J U : Type) :
    Slot l M ⊕ J ↪ Slot l M ⊕ (J ⊕ U) :=
  ⟨Sum.map id Sum.inl, by
    rintro (i|i) (j|j) <;> simp⟩

lemma enlarge_high (n : TwoFields.Key l M J) :
    TwoFields.high (Finsupp.embDomain (enlarge l M J U) n) = TwoFields.high n := by
  ext i
  change Finsupp.embDomain (enlarge l M J U) n (enlarge l M J U (.inl i)) = _
  simp [TwoFields.high]

lemma enlarge_strip (F : TwoFields.Mixed l M J) :
    TwoFields.strip 0 (rename (enlarge l M J U) F) =
      rename (enlarge l M J U) (TwoFields.strip 0 F) := by
  apply Degrees.same
  intro m
  by_cases h : m ∈ Set.range (Finsupp.embDomain (enlarge l M J U))
  · obtain ⟨n,rfl⟩ := h
    rw [TwoFields.strip_coeff,enlarge_high,rename_entry,rename_entry,TwoFields.strip_coeff]
  rw [TwoFields.strip_coeff,rename_none _ _ _ h,rename_none _ _ _ h,ite_self]

def tagRow (l : ℕ+) (M : Shape) (J : Type) (v : U) : TwoFields.Mixed l M (J ⊕ U) :=
  MeanSeries.letter (.inr (.inr v)) 1

lemma tag_strip (v : U) : TwoFields.strip 0 (tagRow l M J v) = 0 := by
  apply Degrees.same
  intro m
  let a : Slot l M ⊕ (J ⊕ U) := .inr (.inr v)
  have z : entry m (0 : TwoFields.Mixed l M (J ⊕ U)) = 0 := map_zero (projection m)
  rw [TwoFields.strip_coeff,tagRow,MeanSeries.letter,readAtom,z]
  by_cases d : Finsupp.single a 1 = m
  · have b : TwoFields.high (Finsupp.single a 1) = (0 : Slot l M →₀ ℕ) := by
      ext; simp [TwoFields.high,a]
    rw [← d,b]
    simp [Degrees.deg,slots]
  rw [if_neg d,ite_self]

lemma tag_ev (v : U) (x : J ⊕ U → ℂ) (y : Slot l M → ℝ) :
    ev (TwoFields.combined y x) (tagRow l M J v) = x (.inr v) := by
  unfold ev
  rw [tsum_eq_single (Finsupp.single (.inr (.inr v)) 1)]
  · simp [tagRow,MeanSeries.letter,readAtom,Occurrence.power,Finsupp.prod_single_index,TwoFields.combined]
  intro m h
  simp [tagRow,MeanSeries.letter,readAtom,h.symm]

lemma tag_price (v : U) (a : U → Point (fine l M) 1) :
    cost (w (TwoFields.mark (Sum.elim p a)) (angleRate l hσ) {a v}) (tagRow l M J v) = 1 := by
  rw [tagRow,MeanSeries.letter,atomCost]
  simp [w,TwoFields.mark]

#print axioms enlarge_high
#print axioms enlarge_strip
#print axioms tag_strip
#print axioms tag_ev
#print axioms tag_price
end YMCS.Torus.WilsonLoop.Marked
