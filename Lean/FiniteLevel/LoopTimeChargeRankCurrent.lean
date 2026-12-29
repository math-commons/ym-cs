import LoopTimeChargeSingleMotion
/-!
# With stationary rank at most one only 2k finite determinant tests are needed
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

variable [FiniteDimensional ℂ (static (reduced A.flow))]
    (d : Module.finrank ℂ (static (reduced A.flow)) ≤ 1)
include d

theorem rank_one_current :
    CommonTime.Active (reduced A.flow) ↔
      ∃ m : Fin (2*k), ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, c ≤ currentBend G k (m.val+1) 2 j := by
  rw [short_motion A h a v d 0]
  constructor
  · rintro ⟨w,p,u⟩
    cases w with
    | nil => exact False.elim (u (ground_fixed A))
    | cons m w =>
      have z : w = [] := List.length_eq_zero_iff.mp (by simpa using p)
      subst w
      exact ⟨m,(single_motion A h (a 0) (v.larger h.grows) m).mp u⟩
  rintro ⟨m,q⟩
  exact ⟨[m],le_rfl,(single_motion A h (a 0) (v.larger h.grows) m).mpr q⟩

end Charge

#print axioms Charge.rank_one_current

end YMCS.Torus.WilsonLoop.Time
