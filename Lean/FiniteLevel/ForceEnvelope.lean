import ForceFine
/-!
# A common exponential envelope for exact and linearized face tests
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


def amp (R : ℝ) := Real.exp (6*R^2)
def loss (R β : ℝ) := 8*R^3/β

variable {R β : ℝ} {w : ℂ}
variable (r : 1 ≤ R) (b : R^2 ≤ β) (h : ‖w‖ ≤ R)
include r b h

variable {X v : ℝ} (j : 0 ≤ X) (a : X ≤ 2) (l : v^2 ≤ 2*X)

include j a l
lemma envelope :
    let L := pure β w v
    let T := bentExp β w X v
    ‖Complex.exp L‖ ≤ amp R * Real.exp (β/2*X) ∧
    ‖Complex.exp T‖ ≤ amp R * Real.exp (β/2*X) ∧
    ‖Complex.exp T - Complex.exp L‖ ≤ (loss R β * amp R) * Real.exp (β/2*X) := by
  have p : 0 < β := (by positivity : 0 < R^2).trans_le b
  have u := pure_size r b h l
  have q := coarse_error r b h j a l
  have z := mul_nonneg p.le j
  dsimp only [amp,loss]
  refine ⟨?_,?_,?_⟩
  · rw [← Real.exp_add]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      (by linarith only [u,z,sq_nonneg R]))
  · rw [← Real.exp_add]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      (by linarith only [u,z,q,norm_sub_norm_le (bentExp β w X v) (pure β w v)]))
  · refine (exp_lip _ _).trans
      ((mul_le_mul (fine_error r b h j l) le_rfl (Real.exp_pos _).le (by positivity)).trans ?_)
    rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    linarith only [u,q]

#print axioms envelope

end Pulse
end YMCS.Torus.WilsonLoop.Time
