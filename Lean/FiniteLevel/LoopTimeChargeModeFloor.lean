import LoopTimeChargeInner
/-!
# Character norm bounds with and without transfer projection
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

lemma mode_norm (i m : ℕ) :
    ‖modeVector A i m‖^2 = ((m:ℝ)+1)^2 * ‖windVector A i m‖^2 := by
  rw [mode_scale,norm_smul,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_pow]

lemma mode_floor [f.NeBot] (h : G.HasLimit f k S) (a : Winds G f i) (m : ℕ) :
    1 ≤ ‖modeVector A i m‖^2 := by
  rw [mode_norm,mul_comm,← div_le_iff₀ (by positivity)]
  exact norm_floor A h a m

lemma mode_short [f.NeBot] (h : G.HasLimit f k S) (a : Winds G f i)
    (v : Tendsto G.beta f atTop) (l : 2*k ≤ m) {c : ℝ}
    (e : ∀ᶠ j in f, c ≤ lengthOverBeta G j) :
    ‖Transfer.project A.flow (modeVector A i m)‖^2 ≤
      ((m:ℝ)+1)^2 * Real.exp (-((m:ℝ)-2*k)^2/16 * c) := by
  rw [mode_scale,map_smul,norm_smul,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_pow]
  exact mul_le_mul_of_nonneg_left (fixed_ceiling A h a v l e) (sq_nonneg _)

end Charge

#print axioms Charge.mode_norm
#print axioms Charge.mode_floor
#print axioms Charge.mode_short

end YMCS.Torus.WilsonLoop.Time
