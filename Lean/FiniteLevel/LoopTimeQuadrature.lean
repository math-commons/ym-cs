import LoopTimeSlabTest
/-!
# Exact quadrature for uniformly sampled unit-time averages
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace UnitTime

def cell (u : ℕ) (t : ℝ) : ℤ := ⌊(u:ℝ)*t⌋
def mean (u : ℕ) (g : ℤ → ℂ) := (u:ℂ)⁻¹ * ∑ r ∈ range u, g r

lemma cell_measurable (u : ℕ) : Measurable (cell u) :=
  (measurable_const.mul measurable_id).floor

private lemma floor_fixed (r : ℕ) {x : ℝ} (h : x ∈ Set.Ioo (r:ℝ) ((r+1:ℕ):ℝ)) :
    ⌊x⌋ = (r:ℤ) := by
  rw [Int.floor_eq_iff,Int.cast_natCast]
  exact ⟨h.1.le,by simpa only [Nat.cast_add,Nat.cast_one] using h.2⟩

private lemma floor_interval (g : ℤ → ℂ) (r : ℕ) :
    IntervalIntegrable (fun t => g ⌊t⌋) volume (r:ℝ) ((r+1:ℕ):ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by simp)]
  apply IntegrableOn.congr_fun (integrableOn_const (C:=g r) (by simp)) _
    measurableSet_Ioo
  exact fun _ h => (congrArg g (floor_fixed r h)).symm

private lemma floor_integral (g : ℤ → ℂ) (r : ℕ) :
    ∫ t in (r:ℝ)..((r+1:ℕ):ℝ), g ⌊t⌋ = g r := by
  have e : (∫ t in (r:ℝ)..((r+1:ℕ):ℝ), g ⌊t⌋) =
      ∫ _ in (r:ℝ)..((r+1:ℕ):ℝ), g r := by
    rw [intervalIntegral.integral_of_le (by simp : (r:ℝ) ≤ ((r+1:ℕ):ℝ)),
      intervalIntegral.integral_of_le (by simp : (r:ℝ) ≤ ((r+1:ℕ):ℝ)),
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ h => congrArg g (floor_fixed r h)
  rw [e,intervalIntegral.integral_const]
  simp

theorem quadrature {u : ℕ} (p : 0 < u) (g : ℤ → ℂ) :
    ∫ t, g (cell u t) ∂slit = mean u g := by
  have e := intervalIntegral.sum_integral_adjacent_intervals (a:=fun r : ℕ => (r:ℝ))
    (n:=u) fun r _ => floor_interval g r
  simp only [floor_integral,Nat.cast_zero] at e
  have c := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun t => g ⌊t⌋) (by positivity : (u:ℝ) ≠ 0)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    mul_zero,mul_one,← e,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast] at c
  exact c

theorem quadrature_two {u : ℕ} (p : 0 < u) (g : ℤ → ℂ)
    (i : Integrable (fun z : ℝ × ℝ => g (cell u z.1 + cell u z.2)) (slit.prod slit)) :
    ∫ z : ℝ × ℝ, g (cell u z.1 + cell u z.2) ∂slit.prod slit =
      mean u (fun r => mean u (fun s => g (r+s))) := by
  rw [integral_prod _ i]
  have e (r : ℤ) : ∫ t, g (r + cell u t) ∂slit = mean u (fun s => g (r+s)) :=
    quadrature p (fun s => g (r+s))
  simp_rw [e]
  exact quadrature p (fun r => mean u (fun s => g (r+s)))
end UnitTime

#print axioms UnitTime.cell_measurable
#print axioms UnitTime.quadrature
#print axioms UnitTime.quadrature_two

end YMCS.Torus.WilsonLoop.Time
