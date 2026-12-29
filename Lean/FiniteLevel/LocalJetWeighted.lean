import LocalJetRecover
/-!
# A geometric tail bound on the logarithm for the exact signed integration parameters
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence MeasureTheory
open YMCS.Marked.Rows
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (s : Spare P)
variable [LinearOrder ι] [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [Countable α] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s))
  {B : Finset ι} {x : ι} (hx : x ∈ B)

def jet (B : Finset ι) (x : ι) (m : α →₀ ℕ) : ℂ :=
  (2:ℂ)⁻¹ ^ highOrder V m * coeff (boost V) (half P s) μ B x m

omit [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma jet_norm (B : Finset ι) (x : ι) (m : α →₀ ℕ) :
    2 ^ highOrder V m * ‖jet V P s μ B x m‖ = ‖coeff (boost V) (half P s) μ B x m‖ := by
  rw [jet,norm_mul,norm_pow,norm_inv,Complex.norm_ofNat,inv_pow,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

include dim row hx

theorem weighted :
    let g := fun m => (2:ℝ) ^ highOrder V m * ‖jet V P s μ B x m‖
    Summable g ∧ (∑' m, g m) ≤ 1 := by
  obtain ⟨a,b,_⟩ := coefficients (boost V) (half P s) μ dim
    (row_boost V P s row) (half_slack P s) hx
  have e := half_slack P s
  have r := (half P s).tp
  have p := (div_le_one (r.trans e)).mpr e.le
  simp only [jet_norm]
  exact ⟨a,b.trans (pow_le_one₀ (div_nonneg r.le (r.trans e).le) p)⟩

theorem realized (v : α → ℂ) (h : ∀ a, ‖v a‖ ≤ 1) :
    actual V (twice P s) μ B v ≠ 0 ∧ actual V (twice P s) μ (B.erase x) v ≠ 0 ∧
    HasSum (fun m => power v m * jet V P s μ B x m)
      (Complex.log (actual V (twice P s) μ B v / actual V (twice P s) μ (B.erase x) v)) := by
  obtain ⟨_,_,q⟩ := coefficients (boost V) (half P s) μ dim
    (row_boost V P s row) (half_slack P s) hx
  have b := q (discount V v) (discount_bound V h)
  simp only [actual_discount,power_discount] at b
  refine ⟨b.1,b.2.1,?_⟩
  simpa only [jet,mul_assoc,mul_left_comm,mul_comm] using b.2.2

#print axioms jet_norm
#print axioms weighted
#print axioms realized

end YMCS.Curvature.Jet
