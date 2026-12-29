import RectTrace
import RectLaw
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
open YMCS.HighForm Slice.Continuation YMCS.SignedCover.TiltDisk
variable (a : Rect M N)
  {A₀ : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (P : Form (Slice.bare l M τ A₀ V₀ U₀))
  (Q : Form (Slice.bare l N τ D₀ (a.copy V₀) ((a.finer l).copy U₀)))

theorem Rect.factor_log (p : 0 < t) (r : 0 < R) :
    a.degree*log (stationaryFactor volume P t R) - log (stationaryFactor volume Q t R) =
      -(a.degree*log (LinearMap.det P.op) - log (LinearMap.det Q.op))/2 := by
  rw [log_stationary P p r,log_stationary Q p r,a.size_modes l,Nat.cast_mul]
  ring

lemma Rect.diagonal (q : ∀ x, Q.op (a.diagonalMap l x) = a.diagonalMap l (P.op x))
    (t : ℝ) (x : Modes l M) :
    Slice.offset Q t (x ∘ a.slot) = a.diagonalMap l (Slice.offset P t x) := by
  rw [Slice.offset,Slice.offset,map_smul]
  exact congrArg (t • ·) (functions P.symm Q.symm (fun r => (Real.sqrt r)⁻¹)
    q (WithLp.toLp 2 x))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
