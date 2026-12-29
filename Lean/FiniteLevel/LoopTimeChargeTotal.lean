import LoopTimeChargeMenu
/-!
# A single nonnegative statistic for a finite stationary rank bound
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
noncomputable def score (i k r : ℕ) :=
  ∑ p ∈ (finite_menu k r).toFinset,
    ((p.1.val+1:ℕ):ℝ)*CommonTime.energy (reduced A.flow) (wordState A i (p.1::p.2)) 2

lemma bend_nonneg (i : ℕ) (w : List (Fin (2*k))) :
    0 ≤ CommonTime.energy (reduced A.flow) (wordState A i w) 2 := by
  rw [show 2 = 1+1 from rfl,CommonTime.energy_square]
  exact sq_nonneg _

theorem total_limit (h : G.HasLimit f k S) (a : Winds G f i)
    (e : Tendsto (lengthOverBeta G) f atTop) (r : ℕ) :
    Tendsto (totalBend G k r) f (𝓝 (score A i k r)) := by
  unfold totalBend score
  apply tendsto_finsetSum
  intro p _
  have b := word_bend A h a e p.1 p.2 2
  have u := tendsto_const_nhds (x:=(0:ℝ)) |>.max b
  rwa [max_eq_right (mul_nonneg (Nat.cast_nonneg _) (bend_nonneg A _ _))] at u

end Charge

#print axioms Charge.bend_nonneg
#print axioms Charge.total_limit

end YMCS.Torus.WilsonLoop.Time
