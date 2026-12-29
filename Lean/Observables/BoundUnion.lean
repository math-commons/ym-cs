import BoundSeries

/-!
# Geometry for the joint occurrence expansion
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.BoundMarks
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {n : ℕ} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    {J : Type} (p : J → Point (fine l M) 1)
    (A : Fin n → A (TwoFields.Key l M J)) (q : Fin n → Site (fine l M))
open TwoFields (Key low combined whereAt joint_unit)

variable (G : TwoFields.Source l M J) {ξ : ℝ}
abbrev Letters (l : ℕ+) (M : Shape) (J : Type) (n : ℕ) :=
  TwoFields.Letter l M J ⊕ Letter l M J n

def alphabet :=
  YMCS.Marked.Rows.attach (TwoFields.input s p G) (high s p A q) Prod.fst
def location : Free l M ⊕ Fin n → Scaled l M :=
  Sum.elim (anchor l M) (scaledSite l ∘ q)
def geometry := Sum.elim (TwoFields.footprint p) (footprint p q)
def width := Sum.elim (TwoFields.distanceCost p) (extent p q)
def lowPart : Letters l M J n → J →₀ ℕ :=
  Sum.elim TwoFields.external external
def factor := Sum.elim (TwoFields.rebate s p) (repay s p q)
def tag : Letters l M J n → Option (Fin n) := idTag Prod.fst

lemma split_tag {ι α η : Type} (V : Input ι α Colour.Triple ℂ)
    (W : Input ι η Colour.Triple ℂ) (k : η → Fin n) (a : η) (i : ι ⊕ Fin n)
    (h : i ∈ (YMCS.Marked.Rows.attach V W k).S (.inr a)) :
    i = YMCS.Marked.Rows.right (k a) ∨ i ∈ (W.S a).map YMCS.Marked.Rows.left :=
  mem_insert.mp h

lemma includes : ∀ a, ∀ j ∈ (alphabet s p A q G).S a, location q j ∈ geometry p q a := by
  rintro (a|a) j hj
  · obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
    exact TwoFields.keeps_high p a k hk
  rcases split_tag (TwoFields.input s p G) (high s p A q) Prod.fst a j hj with rfl|h
  · exact base p q a
  obtain ⟨k,hk,rfl⟩ := mem_map.mp h
  exact keeps_high s p A q a k hk

lemma contains : ∀ a : Letters l M J n, ∀ j ∈ (lowPart a).support,
    TwoFields.whereAt p j ∈ geometry p q a := by
  rintro (a|a)
  · exact TwoFields.keeps_low p a
  · exact keeps_low p q a

lemma nn : ∀ a, 0 ≤ width p q a := by
  rintro (a|a)
  · exact TwoFields.nonneg p a
  · exact extent_nonneg p q a

lemma span : ∀ a, ∀ x ∈ geometry p q a, ∀ y ∈ geometry p q a, dist x y ≤ width p q a := by
  rintro (a|a) x hx y hy
  · exact TwoFields.fits p a _ hx _ hy
  · exact (le_mul_of_one_le_left dist_nonneg one_le_two).trans (fits p q a x hx y hy)

lemma allowance : ∀ a, ‖factor s p q a‖ * exp (rateOut s * width p q a) ≤ 1 := by
  rintro (a|a)
  · exact TwoFields.allowance s p a
  · change ‖repay s p q a‖ * exp (rateOut s * extent p q a) ≤ 1
    rw [repay,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,← exp_add,neg_add_cancel,exp_zero]

lemma separated (u : J → ℂ) :
    TaylorLog.decorate lowPart u (factor s p q) = Sum.elim (TwoFields.factors s p u)
      (TaylorLog.decorate external u (repay s p q)) := by
  funext a
  cases a <;> rfl

#print axioms split_tag
#print axioms includes
#print axioms contains
#print axioms nn
#print axioms span
#print axioms allowance
#print axioms separated

end YMCS.Torus.Vacuum.Slice.BoundMarks
