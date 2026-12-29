import LoopTimeChargeCurrentLimit
/-!
# A finite determinant screening criterion for survival of the fundamental state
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
variable [f.NeBot] (h : G.HasLimit f k S) (a : Winds G f i)
    (e : Tendsto (lengthOverBeta G) f atTop)
include h a e

theorem fundamental_criterion (p : 0 < t) :
    A.M i A.vacuum ∈ contact A.flow ↔
      Tendsto (responseSample G k 1 (t+t)) f (𝓝 0) := by
  rw [← Transfer.kernel _ p,LinearMap.mem_ker]
  have b := fundamental_limit A h a e p
  constructor
  · intro z
    change A.flow.T t (A.M i A.vacuum) = 0 at z
    simpa only [z,norm_zero,zero_pow (by decide : 2 ≠ 0),neg_zero] using b
  intro u
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp (tendsto_nhds_unique b u)))

theorem persistent_criterion (p : 0 < t) :
    A.M i A.vacuum ∉ contact A.flow ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in f, responseSample G k 1 (t+t) j ≤ -c := by
  have b := fundamental_limit A h a e p
  constructor
  · rw [← Transfer.kernel _ p,LinearMap.mem_ker]
    intro z
    have d : 0 < ‖A.flow.T t (A.M i A.vacuum)‖^2 := pow_pos (norm_pos_iff.mpr z) _
    exact ⟨_/2,half_pos d,(b.eventually_lt_const (neg_lt_neg (half_lt_self d))).frequently.mono
      fun _ u => u.le⟩
  rintro ⟨c,q,u⟩ z
  have y := (fundamental_criterion A h a e p).mp z
  obtain ⟨j,r,s⟩ := (u.and_eventually (y.eventually_const_lt (neg_lt_zero.mpr q))).exists
  exact r.not_gt s

end Charge

#print axioms Charge.fundamental_criterion
#print axioms Charge.persistent_criterion

end YMCS.Torus.WilsonLoop.Time
