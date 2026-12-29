import LoopTimeChargeWordBend
/-!
# Finite detection of all motion on a pure winding grid of bounded stationary rank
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

def finiteSignal (G : Grid I) (f : Filter I) (k r : ℕ) : Prop :=
  ∃ m : Fin (2*k), ∃ w : List (Fin (2*k)), w.length < r ∧
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, c ≤ wordBend G m w 2 j

variable [f.NeBot] (h : G.HasLimit f k S)
include h

theorem finite_activity {r : ℕ} (a : Winds G f i) (e : Tendsto (lengthOverBeta G) f atTop)
    (z : finiteSignal G f k r) : CommonTime.Active (reduced A.flow) := by
  obtain ⟨m,w,_,q⟩ := z
  exact motion_active _ _ ((word_motion A h a e m w).mpr q)

theorem finite_signal {r : ℕ} (a : OnlyWinds G f) (v : Cubic G)
    [FiniteDimensional ℂ (static (reduced A.flow))]
    (d : Module.finrank ℂ (static (reduced A.flow)) ≤ r) :
    CommonTime.Active (reduced A.flow) ↔ finiteSignal G f k r := by
  refine ⟨fun b => ?_,finite_activity A h (a 0) (v.larger h.grows)⟩
  obtain ⟨w,l,u⟩ := (short_motion A h a v d 0).mp b
  cases w with
  | nil => exact False.elim (u (ground_fixed A))
  | cons m w =>
    exact ⟨m,w,l,(word_motion A h (a 0) (v.larger h.grows) m w).mp u⟩

end Charge

#print axioms Charge.finite_activity
#print axioms Charge.finite_signal

end YMCS.Torus.WilsonLoop.Time
