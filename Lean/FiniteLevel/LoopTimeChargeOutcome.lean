import LoopTimeChargeCubic
/-!
# Spectral consequences on cubic limits and matched thermal schedules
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
structure Outcome (i k : ℕ) : Prop where
  size : ¬FiniteDimensional ℂ (contact A.flow)
  collapsed : ∀ m, 2*k < m → windVector A i m ≠ 0 ∧ ∀ t, 0 < t → A.flow.T t (windVector A i m) = 0
  orthogonal : ∀ m n, m+2*k < n → ⟪modeVector A i m,modeVector A i n⟫_ℂ = 0
  square : compress A.flow (A.M i ^ 2) ≠ compress A.flow (A.M i) ^ 2

theorem cubic_outcome [f.NeBot] (h : G.HasLimit f k S) (a : Winds G f i) (b : Cubic G) :
    Outcome A i k := by
  have v := b.finer h.grows
  have e := b.larger h.grows
  exact ⟨infinite_expanding A h a v e,fun m l => ⟨nonzero A h a m,fun _ q => killed A h a v e l q⟩,
    fun _ _ l => mode_orthogonal A h a v e l,compression_fails A h a v zero_lt_one
      (e.eventually (eventually_ge_atTop 1))⟩

theorem winding_series [f.NeBot] (L : I → ℕ) (W : I → Mesh 1)
    {C : Bath.Choices L W} (h : (Bath.series L W C).HasLimit f k S)
    (z : ∀ᶠ j in f, C j i = Spatial.winding (Bath.cube (W j) (L j)) 1) :
    Outcome A i k :=
  cubic_outcome A h z (series_cubic _ _ _)

end Charge

#print axioms Charge.cubic_outcome
#print axioms Charge.winding_series

end YMCS.Torus.WilsonLoop.Time
