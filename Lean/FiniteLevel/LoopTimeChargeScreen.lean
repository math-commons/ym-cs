import LoopTimeChargeSpan
/-!
# The projected time-zero polynomial space has dimension at most twice the level plus one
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

open Transfer
def screen (i k : ℕ) : Submodule ℂ (Transfer.support A.flow) :=
  Submodule.span ℂ (Set.range (fun u : Fin (2*k+1) =>
    Transfer.project A.flow (modeVector A i u.val)))

instance screen_finite (i k : ℕ) : FiniteDimensional ℂ (screen A i k) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem screen_rank (i k : ℕ) : Module.finrank ℂ (screen A i k) ≤ 2*k+1 := by
  exact (finrank_range_le_card (R:=ℂ)
    (fun u : Fin (2*k+1) => Transfer.project A.flow (modeVector A i u.val))).trans_eq (Fintype.card_fin _)

theorem Outcome.screened {i k : ℕ} (u : Outcome A i k) (P : Polynomial ℂ) :
    Transfer.project A.flow (vector A i P) ∈ screen A i k := by
  apply cheb_span
  intro m
  by_cases l : m ≤ 2*k
  · exact Submodule.subset_span ⟨⟨m,by omega⟩,rfl⟩
  have z := no_contact A.flow (Transfer.project A.flow (modeVector A i m)).property
    zero_lt_one (by rw [propagate_project _ zero_lt_one,mode_scale,map_smul,
      (u.collapsed m (by omega)).2 _ zero_lt_one,smul_zero])
  rw [show Transfer.project A.flow (modeVector A i m) = 0 from Subtype.ext z]
  exact Submodule.zero_mem _

end Charge

#print axioms Charge.screen_finite
#print axioms Charge.screen_rank
#print axioms Charge.Outcome.screened

end YMCS.Torus.WilsonLoop.Time
