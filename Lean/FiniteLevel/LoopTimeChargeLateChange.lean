import LoopTimeChargeChange
/-!
# High powers lose their real part on every active vector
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

open Transfer
variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem late_change {R : E →L[ℂ] E} (b : R + star R = A.M i + A.M i)
    (u : R ∈ unitary (E →L[ℂ] E)) (l : 2*k < m) (x : Transfer.support A.flow) :
    ‖(R^(m+2)) x - x‖^2 = 2*‖(x:E)‖^2 := by
  have z : ⟪((R^(m+2) + star (R^(m+2))) (x:E)),(x:E)⟫_ℂ = 0 := by
    rw [← mode_powers A b u]
    apply (Submodule.mem_orthogonal _ _).mp x.property
    exact Submodule.sub_mem _ (mode_into_contact A h a v i (by omega) x)
      (mode_into_contact A h a v i l x)
  rw [_root_.add_apply,inner_add_left] at z
  change _ + ⟪ContinuousLinearMap.adjoint (R^(m+2)) x,(x:E)⟫_ℂ = 0 at z
  rw [ContinuousLinearMap.adjoint_inner_left,← inner_conj_symm (x:E)] at z
  have y := congrArg Complex.re z
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at y
  rw [norm_sub_sq (𝕜:=ℂ),power_norm u,RCLike.re_to_complex]
  linarith

end Charge

#print axioms Charge.late_change

end YMCS.Torus.WilsonLoop.Time
