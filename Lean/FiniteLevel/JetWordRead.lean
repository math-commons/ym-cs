import JetWordIntegral
/-!
# Exact evaluation of a lifted word by its vertex variables
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace YMCS.Curvature.WordBound
open Monomials OrderedExp CountWords AbsoluteSeries OwnerLimit Evaluation

variable {ι α E : Type} [LinearOrder ι] [MeasurableSpace E] [Countable ι] [Countable α]
  (D : Data ι α E ℂ) {b : ℝ} (d : ℕ) (hb : 1 ≤ b)

def counts (w : Word α) : α →₀ ℕ := ∑ i, Finsupp.single (w.2 i) 1

def rebate (p : α → ℕ) (b : ℝ) (d : ℕ) (w : Word α) : ℂ :=
  (weight p b d w : ℂ)⁻¹

def signals (p : α → ℕ) (b : ℝ) (d : ℕ) (u : α → ℂ) (w : Word α) :=
  Occurrence.power u (counts w) * rebate p b d w

variable {u : α → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1)

omit [Countable α] in
include hu hb in
lemma signals_le (p : α → ℕ) (w : Word α) :
    ‖signals p b d u w‖ ≤ 1 := by
  have h : 1 ≤ weight p b d w := one_le_pow₀ hb
  rw [signals,rebate,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le h)]
  exact mul_le_one₀ ((Occurrence.character u hu).le _) (by positivity) (inv_le_one_of_one_le₀ h)

omit [Countable α] in
include hu in
theorem ordered_power (w : Word α) :
    Occurrence.power u (counts w) = ∏ i, u (w.2 i) := by
  let f : Multiplicative (α →₀ ℕ) →* ℂ :=
    { toFun := fun z => Occurrence.power u z.toAdd
      map_one' := (Occurrence.character u hu).zero
      map_mul' := fun x y => (Occurrence.character u hu).prod x.toAdd y.toAdd }
  change f (Multiplicative.ofAdd (∑ i, Finsupp.single (w.2 i) 1)) = _
  rw [ofAdd_sum,map_prod]
  exact prod_congr rfl fun _ _ => Occurrence.point u hu _

def readout (p : α → ℕ) (hb : 1 ≤ b) (hu : ∀ a, ‖u a‖ ≤ 1) :=
  Occurrence.character (signals p b d u) (signals_le d hb hu p)

lemma read_letter (B : Finset ι) (i : ι) (X : ι → E) (w : Word α) :
    test (readout d D.degree hb hu) (letter D d hb B i X w) =
      value (fun a => u a * restrict D.form B i X a) w := by
  have eq : value (fun a => u a * restrict D.form B i X a) w =
      Occurrence.power u (counts w) * value (restrict D.form B i X) w := by
    rw [ordered_power hu w,OrderedExp.value,OrderedExp.value,wt,wt,prod_mul_distrib]
    simp only [Complex.real_smul]
    ring
  rw [eq,← show (if D.lists.S (i,w) ⊆ B then D.lists.φ (i,w) X else 0) =
    value (restrict D.form B i X) w from (assign D.form B).kept i w X]
  unfold letter
  split
  · have e (c : ℂ) (m : Index α) : c • atom m 1 = atom m c := by
      rw [atom,atom,← UniformSpace.Completion.coe_smul,AddMonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    change test _ (((weight D.degree b d w:ℂ) * D.lists.φ (i,w) X) •
      atom (Finsupp.single w 1) 1) = _
    rw [e,basis_eval,readout,Occurrence.point,signals,rebate]
    have h : (weight D.degree b d w:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos (zero_lt_one.trans_le hb) _).ne'
    field_simp
  · rw [map_zero,mul_zero]

omit [Countable α] in
include hu in
lemma available (B : Finset ι) (i : ι) (X : ι → E) :
    Summable (fun a => ‖u a * restrict D.form B i X a‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu a)).trans
      (restrict_bound D.form i X a)) D.abs

theorem read_column (B : Finset ι) (i : ι) (X : ι → E) :
    test (readout d D.degree hb hu) (column D d hb B i X) =
      NormedSpace.exp (∑' a, u a * restrict D.form B i X a) := by
  have v := available D hu B i X
  rw [column,map_add,unit_eval,(test _).map_tsum (converges D d hb B i X)]
  simp_rw [read_letter]
  rw [(ordered v.of_norm.hasSum v).tsum_eq,add_sub_cancel]

end YMCS.Curvature.WordBound
end
