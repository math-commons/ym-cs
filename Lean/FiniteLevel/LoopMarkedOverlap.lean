import LoopMarkedWithPrice

/-!
# Exact two-slot logarithm as the difference of physical single-slot ratios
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

variable [Fintype J]
    (anchor : I → Site (fine l M))


variable (src : ExactSource s E t b ε δ G)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))

omit [Fintype J] in
lemma cut_scalar (X : Series K) (A : Set K) (y : ℝ) :
    cut A (y • X) = y • cut A X := by
  apply YMCS.Degrees.same
  intro n
  simp only [cut,retain_entry,AbsoluteSeries.scale]
  split <;> simp

omit [Fintype J] in
lemma cut_add (X Z : Series K) (A : Set K) :
    cut A (X + Z) = cut A X + cut A Z := by simpa using cut_linear A X Z 1

omit [Fintype J] in
lemma split_touch (X : Series K) (A : Set K) : cut A X + touch A X = X := by
  unfold touch
  abel

include co in
omit [Fintype J] in
lemma ratio_hide (r : Here E e t b) (X Z : Series K) (j : I) :
    relativeMass e S X Z s G ε δ (hideAt e A z {j} r) =
      relativeMass e S (cut (B j) X) (cut (B j) Z) s G ε δ r := by
  rw [relativeMass,relativeMass,← cut_add,mark_cut e S _ A B z co r j,mark_cut e S _ A B z co r j]

include co z in
omit [Fintype J] in
lemma both_log {L : Series J} (g : Rooted e S R A B s E t b ε δ G L)
    (i j : I) (r : Here E e t b) :
    ev r.x (touch (A j) (touch (A i) L)) =
      relativeMass e S (cut (B i) R) (touch (B i) R) s G ε δ r -
      relativeMass e S (cut (B j) (cut (B i) R)) (cut (B j) (touch (B i) R)) s G ε δ r := by
  rw [ev_touch _ _ r.unit,← hide_once e A z r j,g i r,g i (hideAt e A z {j} r),
    ratio_hide e S A B z co]

#print axioms cut_scalar
#print axioms cut_add
#print axioms split_touch
#print axioms ratio_hide
#print axioms both_log
end YMCS.Torus.WilsonLoop.Marked
