import LoopTimeChargeTotal
/-!
# One finite-lattice statistic detects the whole pure winding activity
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

theorem motion_score (i : ℕ) :
    CommonTime.Active (reduced A.flow) ↔ 0 < score A i k r := by
  rw [short_signal A h a v d i,score]
  have p (m : Fin (2*k)) : (0:ℝ) < ((m.val+1:ℕ):ℝ) := by positivity
  constructor
  · rintro ⟨w,l,q⟩
    cases w with
    | nil =>
      have z := (motion_iff _ (Transfer.injective _ zero_lt_one) _).mpr q
      exact False.elim (z (ground_fixed A))
    | cons m w =>
      refine sum_pos' (fun s _ => mul_nonneg (p _).le (bend_nonneg A _ _)) ?_
      exact ⟨(m,w),((finite_menu k r).mem_toFinset).mpr l,mul_pos (p _) q⟩
  intro b
  by_contra! q
  refine b.not_ge (sum_nonpos ?_)
  rintro ⟨m,w⟩ z
  exact mul_nonpos_of_nonneg_of_nonpos (p m).le
    (q (m::w) (((finite_menu k r).mem_toFinset).mp z))

theorem one_test : CommonTime.Active (reduced A.flow) ↔
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, c ≤ totalBend G k r j := by
  rw [motion_score A h a v d 0,tests_positive (total_limit A h (a 0) (v.larger h.grows) r)]

end Charge

#print axioms Charge.motion_score
#print axioms Charge.one_test

end YMCS.Torus.WilsonLoop.Time
