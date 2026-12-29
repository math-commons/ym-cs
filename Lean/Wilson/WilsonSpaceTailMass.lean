import WilsonSpaceTailBump
/-!
# Recovery of localized spatial mass under refinement
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {P : ∀ i, Plane.Base (N i) → ℂ} (v : BoundedPower P)


namespace Bump

variable (f : Bump)

def price (N : Shape) (y : Plane.Base N) :=
  f.fn (chart N y) / (Fintype.card (Plane.Base N):ℝ)

def total (N : Shape) := ∑ y, f.price N y

theorem price_nonneg (N : Shape) (y : Plane.Base N) : 0 ≤ f.price N y :=
  div_nonneg (f.nonneg _) (Nat.cast_nonneg _)

theorem price_complex (N : Shape) (y : Plane.Base N) :
    sample N f.window y = (f.price N y:ℂ) := by
  simp only [sample,price,Complex.ofReal_div,Complex.ofReal_natCast]
  rfl

theorem total_avg (N : Shape) : avg N f.window.val 0 = (f.total N:ℂ) := by
  simp only [avg,total,add_zero,Complex.ofReal_sum]
  exact sum_congr rfl (fun y _ => f.price_complex N y)

theorem mass_limit (m : RefinesSpace N) :
    Tendsto (fun i => f.total (N i)) atTop (𝓝 f.mass) := by
  have a := avg_limit m f.window.val
  simp_rw [f.total_avg] at a
  have e : (∫ y, f.window.val y ∂areaLaw) = (f.mass:ℂ) :=
    integral_complex_ofReal
  rw [e] at a
  exact
    Complex.continuous_re.continuousAt.tendsto.comp a

#print axioms price_nonneg
#print axioms price_complex
#print axioms total_avg
#print axioms mass_limit

end Bump
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
