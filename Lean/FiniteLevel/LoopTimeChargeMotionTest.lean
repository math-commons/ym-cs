import LoopTimeChargeMotion
/-!
# A strict three-time determinant criterion excludes purely stationary screening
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

open CommonTime Transfer

lemma tests_positive [f.NeBot] {g : I → ℝ} {x : ℝ} (h : Tendsto g f (𝓝 x)) :
    0 < x ↔ ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, c ≤ g j := by
  constructor
  · intro p
    exact ⟨x/2,half_pos p,(h.eventually_const_lt (half_lt_self p)).frequently.mono fun _ e => e.le⟩
  rintro ⟨c,p,w⟩
  exact p.trans_le (le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds h w)

variable [f.NeBot] (h : G.HasLimit f k S) (a : Winds G f i)
    (e : Tendsto (lengthOverBeta G) f atTop)
include h a e

theorem bend_motion (q : 0 < m) :
    ¬ invariant (reduced A.flow) (Transfer.project A.flow (windVector A i m)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, c ≤ currentBend G k m 2 j := by
  rw [motion_iff _ (Transfer.injective _ zero_lt_one),
    ← tests_positive (current_bend A h a e m 2 (by decide)),
    mul_pos_iff_of_pos_left (by exact_mod_cast q : (0:ℝ) < m)]

theorem fundamental_motion :
    ¬ invariant (reduced A.flow) (Transfer.project A.flow (A.M i A.vacuum)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, c ≤ currentBend G k 1 2 j := by
  simpa only [first_vector] using bend_motion A h a e (by decide : 0 < 1)

theorem active_of_bend (q : 0 < m) (z : ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f,
    c ≤ currentBend G k m 2 j) : CommonTime.Active (reduced A.flow) :=
  motion_active _ _ ((bend_motion A h a e q).mpr z)

end Charge

#print axioms Charge.tests_positive
#print axioms Charge.bend_motion
#print axioms Charge.fundamental_motion
#print axioms Charge.active_of_bend

end YMCS.Torus.WilsonLoop.Time
