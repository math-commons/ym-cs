import LoopTimeChargeModeFloor
/-!
# Exact finite bandwidth and stabilized high-charge norm on expanding tori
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
variable [f.NeBot]
variable (h : G.HasLimit f k S) (a : Winds G f i) (v : Tendsto G.beta f atTop)
include h a v

variable (e : Tendsto (lengthOverBeta G) f atTop)
include e

theorem mode_killed (l : 2*k < m) : modeVector A i m ∈ contact A.flow := by
  rw [mode_scale]
  exact Submodule.smul_mem _ _ (contact_member A h a v e l)

theorem mode_vacuum (l : 2*k < m) : ⟪A.vacuum,modeVector A i m⟫_ℂ = 0 := by
  rw [mode_scale,inner_smul_right,orthogonal_vacuum A h a v e l,mul_zero]

theorem mode_orthogonal {n : ℕ} (l : n+2*k < m) :
    ⟪modeVector A i n,modeVector A i m⟫_ℂ = 0 := by
  induction n generalizing m with
  | zero => rw [mode_zero,mode_vacuum A h a v e (by omega)]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [mode_fusion,ih (by omega),mode_vacuum A h a v e (by omega),zero_add]

theorem norm_stabilizes {n : ℕ} (r : k ≤ n) :
    ‖modeVector A i (n+1)‖^2 = ‖modeVector A i n‖^2 := by
  have q := mode_fusion A i n n
  rw [mode_vacuum A h a v e (by omega),add_zero,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at q
  exact_mod_cast q

end Charge

#print axioms Charge.mode_killed
#print axioms Charge.mode_vacuum
#print axioms Charge.mode_orthogonal
#print axioms Charge.norm_stabilizes

end YMCS.Torus.WilsonLoop.Time
