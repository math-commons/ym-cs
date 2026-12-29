import RefCancel
/-!
# A signed two-mesh comparison that does not divide by a loop numerator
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


namespace Data
variable {x y h : ℕ} {D E : Data}

def defect (D E : Data) (x y h : ℕ) : ℂ :=
  D.numerator x y h * E.denominator x y h - E.numerator x y h * D.denominator x y h

theorem price (a : D.denominator x y h ≠ 0) (b : E.denominator x y h ≠ 0) (p : ℝ) :
    ‖D.defect E x y h‖ ≤ p * (‖D.denominator x y h‖ * ‖E.denominator x y h‖) ↔
      dist (D.normalized x y h) (E.normalized x y h) ≤ p := by
  rw [dist_eq_norm,normalized,normalized,div_sub_div _ _ a b,norm_div,norm_mul,
    div_le_iff₀ (mul_pos (norm_pos_iff.mpr a) (norm_pos_iff.mpr b))]
  rw [defect,mul_comm (E.numerator x y h)]

def Compare (W : ℕ → Data) (x y h : ℕ) (p : ℕ → ℝ) : Prop :=
  ∀ n, ‖(W n).defect (W (n+1)) x y h‖ ≤
    p n * (‖(W n).denominator x y h‖ * ‖(W (n+1)).denominator x y h‖)

variable {W : ℕ → Data} {p : ℕ → ℝ}

theorem Compare.limit (m : Compare W x y h p) (s : Summable p)
    (a : ∀ n, (W n).denominator x y h ≠ 0) :
    ∃ t : ℂ, Tendsto (fun n => (W n).normalized x y h) atTop (𝓝 t) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  exact Summable.of_nonneg_of_le (fun _ => dist_nonneg)
    (fun i => (price (a i) (a (i+1)) _).mp (m i)) s

end Data

#print axioms Data.price
#print axioms Data.Compare.limit

end Reference
end YMCS.Torus.WilsonLoop.Time
