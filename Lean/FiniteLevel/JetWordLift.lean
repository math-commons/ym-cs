import JetWordRows
import Occurrence

/-!
# Remember whole words until the rooted logarithm has been estimated

Lift the scalar list at each owner to its own occurrence variable. The
scalar weight b is applied to the whole word with a fixed saturation
degree. There is no change of variables or change of Gaussian law.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace YMCS.Curvature.WordBound
open Monomials OrderedExp CountWords AbsoluteSeries

abbrev Index (α : Type) := Word α →₀ ℕ

variable {ι α E : Type} [LinearOrder ι] [MeasurableSpace E] [Countable ι] [Countable α]
  (D : Data ι α E ℂ) {b : ℝ} (d : ℕ)

omit [Countable α] in
lemma cost_eq (b : ℝ) (x : E) (k : ι × Word α) :
    cost D b d x k =
      (weight D.degree b d k.2 * D.gain k.2) * Majorant.cost D x k := by
  rw [cost,Majorant.cost,Data.envelope,← mul_assoc,mul_assoc (weight _ _ _ _) (D.gain _),
    mul_div_cancel₀ _ (D.gain_pos _).ne']

def book (hb : 1 ≤ b) : Owner.Lists ι (ι × Word α) E (A (Index α)) where
  S := D.lists.S
  o := D.lists.o
  owns := D.lists.owns
  φ := fun k X => ((weight D.degree b d k.2:ℂ) * D.lists.φ k X) •
    atom (Finsupp.single k.2 1) (1:ℂ)
  depends := fun k X Y h => by rw [D.lists.depends k X Y h]
  meas := fun k => (measurable_const.mul (D.lists.meas k)).smul measurable_const
  b := fun k x => (weight D.degree b d k.2 * D.gain k.2) * D.lists.b k x
  measurable_b := fun k => measurable_const.mul (D.lists.measurable_b k)
  nn := fun k x => mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _)
    (D.gain_pos _).le) (D.lists.nn _ _)
  bounded := by
    intro k
    obtain ⟨M,hM⟩ := D.lists.bounded k
    exact ⟨_,fun x => mul_le_mul_of_nonneg_left (hM x)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) (D.gain_pos k.2).le :
        0 ≤ weight D.degree b d k.2 * D.gain k.2)⟩
  gain := fun _ => 1
  positive := fun _ => zero_le_one
  dominated := by
    intro k X
    have h : 0 ≤ weight D.degree b d k.2 := pow_nonneg (zero_le_one.trans hb) _
    rw [norm_smul,norm_atom,norm_one,mul_one,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg h,one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.lists.dominated k X) h

theorem marginal (hb : 1 ≤ b)
    {μ : Measure (ι → E)} {ν : Measure E} (marg : ∀ i, Measure.map (fun X => X i) μ = ν)
    (k : ι × Word α) :
    (book D d hb).w μ k * 4 ^ ((book D d hb).S k).card =
      ∫ x, cost D b d x k ∂ν := by
  simp_rw [cost_eq D d b _ k]
  rw [integral_const_mul,← Majorant.marginal (D:=D) marg,← mul_assoc]
  change (∫ X, weight D.degree b d k.2 * D.gain k.2 *
    D.lists.W k X ∂μ) * _ = _
  rw [integral_const_mul]
  rfl

end YMCS.Curvature.WordBound
end
