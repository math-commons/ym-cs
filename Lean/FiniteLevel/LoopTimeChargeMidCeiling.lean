import LoopTimeChargeStamps
/-!
# Every isolated high character disappears between arbitrary delayed winding words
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

theorem middle_ceiling (h : G.Grows f) (a : OnlyWinds G f)
    (v : Tendsto G.beta f atTop) (l : 2*k ≤ m) (i : ℕ) (x y : History)
    (p : ∀ u ∈ reverse x.word ++ y.word, u.1 ≠ 0) :
    ∀ᶠ j in f, ‖middleSample G k i x y (wilsonPoly m) j‖ ≤
      Real.exp (-((m:ℝ)-2*k)^2/16 * lengthOverBeta G j) := by
  filter_upwards [h.even,h.thermal,a i,a.reading (reverse x.word ++ y.word),distinct_marks h p,
    v.eventually (eventually_ge_atTop (((m:ℝ)-2*k)/8))] with j d b w r u z
  simp only [middleSample,w,read_winding r]
  exact (marked_ceiling d b k m u l (by linarith)).2

theorem middle_zero [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f)
    (v : Cubic G) (l : 2*k < m) (i : ℕ) (x y : History)
    (p : ∀ u ∈ reverse x.word ++ y.word, u.1 ≠ 0) :
    ⟪A.state x,operator A i (wilsonPoly m) (A.state y)⟫_ℂ = 0 := by
  have z : 0 < (m:ℝ)-2*k := sub_pos.mpr (by exact_mod_cast l)
  have g : -((m:ℝ)-2*k)^2/16 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos z _)) (by norm_num)
  exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto
    (middle_limit A h i x y (wilsonPoly m)).norm
    (Real.tendsto_exp_atBot.comp ((v.larger h.grows).const_mul_atTop_of_neg g))
    (middle_ceiling h.grows a (v.finer h.grows) l.le i x y p)

end Charge

#print axioms Charge.middle_ceiling
#print axioms Charge.middle_zero

end YMCS.Torus.WilsonLoop.Time
