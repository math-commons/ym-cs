import LoopTimeChargeFixedAll
/-!
# Stationary rank bounds the number of probes needed to see any motion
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

open Transfer
variable {r : ℕ} [FiniteDimensional ℂ (static (reduced A.flow))]
    (d : Module.finrank ℂ (static (reduced A.flow)) ≤ r)
include d

theorem short_motion (i : ℕ) :
    CommonTime.Active (reduced A.flow) ↔
      ∃ w : List (Fin (2*k)), w.length ≤ r ∧
        ¬ CommonTime.invariant (reduced A.flow) (wordState A i w) := by
  constructor
  · rintro ⟨x,g,p⟩
    by_contra! q
    exact p ((inner_self_eq_zero (𝕜:=ℂ)).mp (g x (fixed_all A h a v i d q x)))
  rintro ⟨w,_,b⟩
  exact motion_active _ _ b

theorem short_signal (i : ℕ) :
    CommonTime.Active (reduced A.flow) ↔
      ∃ w : List (Fin (2*k)), w.length ≤ r ∧
        0 < CommonTime.energy (reduced A.flow) (wordState A i w) 2 := by
  simp only [short_motion A h a v d i,motion_iff _ (Transfer.injective _ zero_lt_one)]

end Charge

#print axioms Charge.short_motion
#print axioms Charge.short_signal

end YMCS.Torus.WilsonLoop.Time
