import LoopTimeChargeHigh
/-!
# Asymptotic orthogonality of character states at any positive winding length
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

variable {c : ℝ} (p : 0 < c) (e : ∀ᶠ j in f, c ≤ lengthOverBeta G j)
include p e

theorem mode_overlaps (n : ℕ) :
    Tendsto (fun m => ⟪modeVector A i n,modeVector A i m⟫_ℂ) atTop (𝓝 0) := by
  induction n with
  | zero =>
    rw [mode_zero]
    exact small_vacuum A h a v p e
  | succ n ih =>
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    have t : Tendsto (fun m : ℕ => n+m+2) atTop atTop :=
      tendsto_atTop_mono (fun m => by simp only [id];omega) tendsto_id
    have z := ih.add ((small_vacuum A h a v p e).comp t)
    rw [zero_add] at z
    exact z.congr fun m => (mode_fusion A i n m).symm

end Charge

#print axioms Charge.mode_overlaps

end YMCS.Torus.WilsonLoop.Time
