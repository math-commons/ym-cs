import DoubleLog
import MeasuredScalar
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


variable {A₀ : Field (fine l M) → ℝ} {U₀ : Field (fine l M)} {V₀ : Field M}
    (P : Form (Slice.bare l M τ A₀ V₀ U₀))
    (F₀ : Field (fine l M) → ℝ)

variable {A₁ : Field (fine l N) → ℝ} {U₁ : Field (fine l N)} {V₁ : Field N}
    (Q : Form (Slice.bare l N τ A₁ V₁ U₁))

theorem log_stationary (p : 0 < t) (r : 0 < R) :
    log (stationaryFactor volume P t R) =
      (Fintype.card (Slice.Free l M) : ℝ) *
        (log (Angular.factor (volume : Measure Colour.Triple)) + 3*log t +
          log (Conditioned.Z (volume : Measure Colour.Triple) R)) -
        log (LinearMap.det P.op)/2 := by
  have a := Angular.factor_pos (volume : Measure Colour.Triple)
  have b := Angular.mass (volume : Measure Colour.Triple) r
  have k := Angular.determinant_pos P
  unfold stationaryFactor
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_inv,Real.log_sqrt k.le,
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem Double.stationary_price (a : Double M N)
    (p : 0 < t) (r : 0 < R) :
    log (stationaryFactor volume P t R) - log (stationaryFactor volume Q t R)/2 =
      -(log (LinearMap.det P.op) - log (LinearMap.det Q.op)/2)/2 := by
  obtain ⟨y,_⟩ := a.modes l
  rw [log_stationary P p r,log_stationary Q p r,Fintype.card_congr y,
    Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Repeated

end
end YMCS.Torus.Vacuum.Forest
