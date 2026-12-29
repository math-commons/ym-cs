import TaylorMean

/-!
# Keeping the low variables of a marked interaction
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

abbrev Live (l : ℕ+) (M : Shape) (J : Type) :=
  {a : Key l M J // 0 < deg (TwoFields.high a)}
abbrev Letter (l : ℕ+) (M : Shape) (J : Type) (n : ℕ) := Fin n × Live l M J

def positions (a : Letter l M J n) :=
  {locate (q a.1)} ∪ TwoFields.mark p '' (a.2.val.support : Set (Slot l M ⊕ J))

def extent (a : Letter l M J n) :=
  2 * (1/(l.val:ℝ) * diam (positions p q a))

def footprint (a : Letter l M J n) : Finset (Scaled l M) :=
  (Set.toFinite (positions p q a)).toFinset.image (resize (1/(l.val:ℝ)))

def toll (x : Site (fine l M)) := w (TwoFields.mark p) s.disk.data.pos.le {locate x}

def repay (a : Letter l M J n) : ℂ := exp (-(rateOut s*extent p q a))

def external (a : Letter l M J n) := low a.2.val

def high : Input (Free l M) (Letter l M J n) Colour.Triple ℂ where
  S a := supportAt (TwoFields.high a.2.val)
  p a := deg (TwoFields.high a.2.val)
  pos a := a.2.property
  d a := deg (TwoFields.high a.2.val)
  extra _ := Or.inl rfl
  loc a j := (slotOf (TwoFields.high a.2.val) j).1
  incl _ j := mem_image_of_mem _ (slot_mem _ j)
  coord a j x := x (slotOf (TwoFields.high a.2.val) j).2
  meas _ _ := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) _).measurable
  odd _ _ _ := rfl
  unit _ _ x := PiLp.norm_apply_le x _
  coeff a := (exp (rateOut s*extent p q a) : ℂ) *
    (((scaleHigh s)^deg (TwoFields.high a.2.val))⁻¹ • entry a.2.val (A a.1))

lemma extent_nonneg (a : Letter l M J n) : 0 ≤ extent p q a :=
  mul_nonneg zero_le_two (mul_nonneg (by positivity) diam_nonneg)

lemma keeps_high (a : Letter l M J n) (i : Free l M) (h : i ∈ (high s p A q).S a) :
    anchor l M i ∈ footprint p q a := by
  refine mem_image.mpr ⟨locate i.val.1,(Set.Finite.mem_toFinset _).mpr (Or.inr ?_),rfl⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  refine ⟨Sum.inl j,?_,rfl⟩
  exact Finsupp.mem_support_iff.mpr (by
    rw [← Finsupp.fst_sumFinsuppEquivProdFinsupp]
    exact Finsupp.mem_support_iff.mp hj)

lemma base (a : Letter l M J n) :
    scaledSite l (q a.1) ∈ footprint p q a :=
  mem_image.mpr ⟨locate (q a.1),(Set.Finite.mem_toFinset _).mpr (Or.inl rfl),rfl⟩

lemma keeps_low (a : Letter l M J n) (j : J) (h : j ∈ (external a).support) :
    TwoFields.whereAt p j ∈ footprint p q a := by
  refine mem_image.mpr ⟨p j,(Set.Finite.mem_toFinset _).mpr (Or.inr ?_),rfl⟩
  refine ⟨Sum.inr j,?_,rfl⟩
  exact Finsupp.mem_support_iff.mpr (by
    rw [← Finsupp.snd_sumFinsuppEquivProdFinsupp]
    exact Finsupp.mem_support_iff.mp h)

lemma fits (a : Letter l M J n) :
    ∀ x ∈ footprint p q a, ∀ y ∈ footprint p q a, 2 * dist x y ≤ extent p q a := by
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [Ward.Path.scaled (by positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem (Set.toFinite _).isBounded
      ((Set.Finite.mem_toFinset _).mp hv) ((Set.Finite.mem_toFinset _).mp hw))
    (by positivity)) zero_le_two

lemma placed : Placed (high s p A q) Prod.fst (anchor l M) (scaledSite l ∘ q)
    (extent p q) (repay s p q) (rateOut s) := by
  refine ⟨extent_nonneg p q,?_,?_⟩
  · intro a i hi
    exact fits p q a _ (keeps_high s p A q a i hi) _ (base p q a)
  · intro a
    rw [repay,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,← exp_add,neg_add_cancel,exp_zero]

#print axioms extent_nonneg
#print axioms keeps_high
#print axioms base
#print axioms keeps_low
#print axioms fits
#print axioms placed

end YMCS.Torus.Vacuum.Slice.BoundMarks
