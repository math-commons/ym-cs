import LoopMarkedTag

/-!
# The unchanged tags and the ordinary angle lift give a coordinated substitution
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

def tagged (U : Type) : K ⊕ U → TwoFields.Mixed l M (J ⊕ U) :=
  Sum.elim (fun i => rename (enlarge l M J U) (S i)) (tagRow l M J)

def tagSet (J : Type) (C : I → Set U) : I → Set (J ⊕ U) :=
  fun i => Sum.inr '' C i

lemma tag_disjoint (C : I → Set U) (i : I) (j : J) :
    includeLow J U j ∉ tagSet J C i := by
  simp [includeLow,tagSet]

lemma tagged_low (v : Slot l M → ℝ) (x : J ⊕ U → ℂ) (i : K) :
    rowAt (tagged S U) v x (.inl i) =
      rowAt S v (x ∘ Sum.inl) i := by
  change ev _ (rename _ _) = _
  rw [rename_ev]
  unfold rowAt
  congr 1
  funext j
  cases j <;> rfl

lemma tagged_ext (v : Slot l M → ℝ) (x : J ⊕ U → ℂ) (i : U) :
    rowAt (tagged S U) v x (.inr i) = x (.inr i) := tag_ev _ _ _

lemma tagged_coordinated (C : I → Set U) :
    Coordinated (tagged S U) (tagSet J C) (tagSet K C) := by
  intro i v x
  have e : (mask (tagSet J C i) x) ∘ Sum.inl = x ∘ Sum.inl := by
    funext j; simp [mask,tagSet]
  funext j
  cases j with
  | inl j => rw [tagged_low,e]; simp [tagSet,mask,tagged_low]
  | inr j => rw [tagged_ext]; simp [tagSet,mask,tagged_ext]

variable (q₀ : U → Point (fine l M) 1)

lemma rename_charge (i : K) (R : TwoFields.Mixed l M J) :
    cost (w (TwoFields.mark (Sum.elim p q₀)) (angleRate l hσ) {a i}) (rename (enlarge l M J U) R) ≤
      cost (w (TwoFields.mark p) (angleRate l hσ) {a i}) R :=
  rename_price _ _ _ _ (by rintro (j|j) <;> rfl) _ _

lemma tagged_allows (h : Allows p hσ a S ξ) :
    Allows (Sum.elim p q₀) hσ (Sum.elim a q₀) (tagged S U) ξ := by
  rintro (i|i)
  · have d := rename_charge p hσ a q₀ i (S i)
    have e := rename_charge p hσ a q₀ i (TwoFields.strip 0 (S i))
    rcases h i with ⟨g,k⟩|⟨g,k⟩
    · refine Or.inl ⟨?_,d.trans k⟩
      have r : rename (enlarge l M J U) (0 : TwoFields.Mixed l M J) = 0 := by
        apply Degrees.same
        intro m
        have q (T : Type) (n : T →₀ ℕ) : entry n (0 : Series T) = 0 := map_zero (projection n)
        by_cases u : m ∈ Set.range (Finsupp.embDomain (enlarge l M J U))
        · obtain ⟨n,rfl⟩ := u
          rw [rename_entry,q,q]
        rw [rename_none _ _ _ u,q]
      change TwoFields.strip 0 (rename _ _) = _
      rw [enlarge_strip,g,r]
    refine Or.inr ⟨d.trans g,?_⟩
    rw [← enlarge_strip] at e
    exact e.trans k
  exact Or.inl ⟨tag_strip _, (tag_price p hσ i q₀).le⟩

#print axioms tagged_low
#print axioms tagged_ext
#print axioms tagged_coordinated
#print axioms rename_charge
#print axioms tagged_allows
end YMCS.Torus.WilsonLoop.Marked
