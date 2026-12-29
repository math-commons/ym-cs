import RectPulse
import DoubleScalar
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm
variable (a : Rect M N)

variable {T₀ : Space2 l M →ₗ[ℝ] Space2 l M} {T₁ : Space2 l N →ₗ[ℝ] Space2 l N}

theorem Rect.others (q : ∀ x, T₁ (a.diagonalMap l x) = a.diagonalMap l (T₀ x))
    (i : Free l N) :
    onAxis T₀ (a.slot i) - onAxis T₁ i =
      ∑ j ∈ (Gibbs.Sheets.fiber a.slot i).erase i, ∑ c : Axis, T₁ (pulse j c) i c := by
  rw [onAxis,onAxis,← sum_sub_distrib,sum_comm (s := (Gibbs.Sheets.fiber a.slot i).erase i)]
  refine sum_congr rfl fun c _ => ?_
  have e := congrArg (fun x : Space2 l N => x i c) (q (pulse (a.slot i) c))
  rw [a.pulses,map_sum,mode_sum,axis_sum] at e
  exact sub_eq_iff_eq_add.mpr (e.symm.trans (sum_erase_add _ _
    ((Gibbs.Sheets.in_fiber i i).mpr rfl)).symm)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
