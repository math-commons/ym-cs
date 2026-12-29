import RowTransfer

/-!
# From ordinary anchored analytic germs to marked rows
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.HighMarks
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {n : ℕ} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    (A : Fin n → HighSeries l M) (q : Fin n → Scaled l M)
    (hσ : 0 ≤ σ)

abbrev Live (l : ℕ+) (M : Shape) := {a : Slot l M →₀ ℕ // 0 < deg a}
abbrev Letter (l : ℕ+) (M : Shape) (n : ℕ) := Fin n × Live l M

def site (i : Slot l M) : Scaled l M := anchor l M i.1

def extent (a : Letter l M n) :=
  2 * diam ({q a.1} ∪ site '' (a.2.val.support : Set (Slot l M)))

def toll (hσ : 0 ≤ σ) (q : Scaled l M) := w site (mul_nonneg zero_le_two hσ) {q}

def repay (σ : ℝ) (a : Letter l M n) : ℂ := exp (-(σ*extent q a))

def high (σ : ℝ) : Input (Free l M) (Letter l M n) Colour.Triple ℂ where
  S a := supportAt a.2.val
  p a := deg a.2.val
  pos a := a.2.property
  d a := deg a.2.val
  extra _ := Or.inl rfl
  loc a j := (slotOf a.2.val j).1
  incl _ j := mem_image_of_mem _ (slot_mem _ j)
  coord a j x := x (slotOf a.2.val j).2
  meas _ _ := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) _).measurable
  odd _ _ _ := rfl
  unit _ _ x := PiLp.norm_apply_le x _
  coeff a := (exp (σ*extent q a) : ℂ) *
    (((scaleHigh s)^deg a.2.val)⁻¹ • entry a.2.val (A a.1))

lemma placed : Placed (high s A q σ) Prod.fst (anchor l M) q (extent q) (repay q σ) σ := by
  refine ⟨fun _ => mul_nonneg zero_le_two diam_nonneg,?_,?_⟩
  · intro a i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Or.inr ⟨x,hx,rfl⟩) (Or.inl rfl)) zero_le_two
  · intro a
    rw [repay,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,← exp_add,neg_add_cancel,exp_zero]

def value (s : Scale l m H) (t : ℝ) (X : Modes l M) (B : HighSeries l M) : ℂ :=
  ∑' a : Live l M, power (fun i => (↑((t/scaleHigh s) * X i.1 i.2):ℂ)) a.val * entry a.val B

lemma term (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t)) (a : Letter l M n) :
    repay q σ a * (high s A q σ).term P X a =
      power (fun i => (↑((P.t/scaleHigh s) * X i.1 i.2):ℂ)) a.2.val * entry a.2.val (A a.1) := by
  have e (i : Free l M) : Input.clip P (X i) = X i := if_pos (by simpa using h i)
  simp only [Input.term,e,high,repay,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_prod]
  erw [slot_product a.2.val X]
  have z := actual_powers (R:=scaleHigh s) (p:=deg a.2.val) (n:=deg a.2.val) (q:=0)
    P.tp (Nat.add_zero _).symm (power (fun i => X i.1 i.2) a.2.val) (entry a.2.val (A a.1))
  simp only [pow_zero,Complex.ofReal_one,inv_one,one_mul] at z
  have y : (↑(exp (-(σ*extent q a))):ℂ) * (↑(exp (σ*extent q a)):ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← exp_add,neg_add_cancel,exp_zero,Complex.ofReal_one]
  calc
    _ = (↑(exp (-(σ*extent q a))):ℂ) * (↑(exp (σ*extent q a)):ℂ) *
        ((↑P.t:ℂ)^deg a.2.val * power (fun i => X i.1 i.2) a.2.val *
          (((↑(scaleHigh s):ℂ)^deg a.2.val)⁻¹ * entry a.2.val (A a.1))) := by ring
    _ = _ := by
      rw [y,one_mul,z]
      have w := value_scaled (fun i : Slot l M => X i.1 i.2) (P.t/scaleHigh s) a.2.val
      simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul] at w
      rw [w]

lemma series (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (P.δ/P.t)) (i : Fin n) :
    YMCS.Marked.Rows.separate (high s A q σ) Prod.fst P (repay q σ) i X = value s P.t X (A i) := by
  unfold YMCS.Marked.Rows.separate
  have hi : Function.Injective (fun a : Live l M => (i,a)) := fun _ _ e => congrArg Prod.snd e
  rw [← hi.tsum_eq]
  · apply tsum_congr
    intro a
    rw [if_pos rfl,term _ _ _ _ X h]
  rintro ⟨j,a⟩ H
  by_cases e : j = i
  · exact ⟨a,by rw [e]⟩
  · exact False.elim (H (if_neg e))

#print axioms placed
#print axioms term
#print axioms series

end YMCS.Torus.Vacuum.Slice.HighMarks
