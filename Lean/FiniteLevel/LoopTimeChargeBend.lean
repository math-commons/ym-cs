import LoopTimeChargeDetection
import LoopTimeGap
/-!
# Three finite angular responses detect curvature of the propagating channel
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

open Transfer CommonTime

def currentBend (G : Grid I) (k m n : ℕ) (j : I) : ℝ :=
  let R (a : ℕ) := responseSample G k m a j
  (R (n+1) - R n) - (R (n+1+1) - R (n+1))

variable (h : G.HasLimit f k S) (a : Winds G f i)
    (e : Tendsto (lengthOverBeta G) f atTop)
include h a e

theorem current_bend (m n : ℕ) (p : 0 < n) :
    Tendsto (currentBend G k m n) f
      (𝓝 ((m:ℝ)*CommonTime.energy (reduced A.flow) (Transfer.project A.flow (windVector A i m)) n)) := by
  have z (r : ℕ) (q : 0 < r) := current_limit A h a e m (show (0:ℝ≥0) < ↑r by exact_mod_cast q)
  have d := z (n+1) (Nat.succ_pos _)
  have u := (d.sub (z n p)).sub ((z (n+1+1) (Nat.succ_pos _)).sub d)
  rw [reduced_energy _ _ p,energy_step,CommonTime.gradient,CommonTime.gradient]
  unfold currentBend
  convert u using 2
  ring_nf

theorem fundamental_bend (n : ℕ) (p : 0 < n) :
    Tendsto (currentBend G k 1 n) f
      (𝓝 (CommonTime.energy (reduced A.flow) (Transfer.project A.flow (A.M i A.vacuum)) n)) := by
  simpa only [first_vector,Nat.cast_one,one_mul] using current_bend A h a e 1 n p

end Charge

#print axioms Charge.current_bend
#print axioms Charge.fundamental_bend

end YMCS.Torus.WilsonLoop.Time
