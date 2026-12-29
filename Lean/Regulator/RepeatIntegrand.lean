import RepeatJac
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

/-- The scalar is separate. The product can include undoing each
conditioned Gaussian factor. The Haar chart is on the displaced modes. -/
def localFactors (s : ℝ) (U : Field (fine l M)) (V : Field M)
    (X : Modes l M) (f : Slice.Free l M → ℝ) :=
  Slice.kernel l M s (Slice.displace l M U X) V * Angular.jac X * ∏ j, f j

theorem Double.factors (a : Double M N) (s : ℝ) (U : Field (fine l M)) (V : Field M)
    (X : Modes l M) (f : Slice.Free l M → ℝ) :
    localFactors s ((a.finer l).copy U) (a.copy V) (X ∘ a.slot) (f ∘ a.slot) =
      localFactors s U V X f ^ 2 := by
  simp only [localFactors,a.displace,a.kernel,a.jac,Function.comp_apply,a.replicate,mul_pow]

def packet (s c : ℝ) (F : Field (fine l M) → ℝ) (U : Field (fine l M)) (V : Field M)
    (X : Modes l M) (f : Slice.Free l M → ℝ) :=
  c * F (Slice.displace l M U X) * localFactors s U V X f

/-- Raw equality in the positive comparison, at a repeated input.
Only the unknown scalar ratio remains besides the entering density. -/
theorem Double.raw (a : Double M N) (s : ℝ) (U : Field (fine l M)) (V : Field M)
    (X : Modes l M) (f : Slice.Free l M → ℝ)
    (F : Field (fine l M) → ℝ) (G : Field (fine l N) → ℝ) (p : 0 < c) (q : 0 < C)
    (j : 0 < F (Slice.displace l M U X))
    (w : 0 < G ((a.finer l).copy (Slice.displace l M U X)))
    (g : 0 < localFactors s U V X f) :
    log (packet s c F U V X f) -
      log (√(packet s C G ((a.finer l).copy U) (a.copy V) (X ∘ a.slot) (f ∘ a.slot))) =
    log (F (Slice.displace l M U X)) - log (G ((a.finer l).copy (Slice.displace l M U X)))/2 +
      (log c - log C/2) := by
  rw [packet,packet,a.displace,a.factors,Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul p.ne' j.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_mul q.ne' w.ne',Real.log_pow]
  push_cast
  ring

end Repeated

end
end YMCS.Torus.Vacuum.Forest
