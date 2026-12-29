import LoopTimeChargeWordResponse
/-!
# A three-response test for each low word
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

def wordBend (G : Grid I) (m : Fin (2*k)) (w : List (Fin (2*k))) (n : ℕ) (j : I) : ℝ :=
  let R (a : ℕ) := wordResponse G m w a j
  (R (n+1) - R n) - (R (n+1+1) - R (n+1))

variable (h : G.HasLimit f k S) (a : Winds G f i)
    (e : Tendsto (lengthOverBeta G) f atTop)
include h a e

theorem word_bend (m : Fin (2*k)) (w : List (Fin (2*k))) (n : ℕ) :
    Tendsto (wordBend G m w n) f
      (𝓝 (((m.val+1:ℕ):ℝ)*CommonTime.energy (reduced A.flow) (wordState A i (m::w)) n)) := by
  have z (r : ℕ) := word_response A h a e m w r
  have u := ((z (n+1)).sub (z n)).sub ((z (n+1+1)).sub (z (n+1)))
  rw [CommonTime.energy_step,CommonTime.gradient,CommonTime.gradient]
  unfold wordBend
  convert u using 2
  ring_nf

theorem word_motion [f.NeBot] (m : Fin (2*k)) (w : List (Fin (2*k))) :
    ¬ CommonTime.invariant (reduced A.flow) (wordState A i (m::w)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, c ≤ wordBend G m w 2 j := by
  rw [motion_iff _ (Transfer.injective _ zero_lt_one),
    ← tests_positive (word_bend A h a e m w 2),
    mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < ((m.val+1:ℕ):ℝ))]

end Charge

#print axioms Charge.word_bend
#print axioms Charge.word_motion

end YMCS.Torus.WilsonLoop.Time
