import LoopTimeChargeSignal
/-!
# The short angular tests form an explicit finite set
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

def menu (k r : ℕ) : Set (Fin (2*k) × List (Fin (2*k))) :=
  {p | p.2.length < r}

theorem finite_menu (k r : ℕ) : (menu k r).Finite := by
  let F : ((n : Fin r) × Fin (2*k) × (Fin n.val → Fin (2*k))) →
      Fin (2*k) × List (Fin (2*k)) := fun u => (u.2.1,List.ofFn u.2.2)
  apply (Set.finite_range F).subset
  rintro ⟨m,w⟩ h
  exact ⟨⟨⟨w.length,h⟩,m,w.get⟩,by simp [F]⟩

def totalBend (G : Grid I) (k r : ℕ) (j : I) :=
  ∑ p ∈ (finite_menu k r).toFinset, max 0 (wordBend G p.1 p.2 2 j)

end Charge

#print axioms Charge.finite_menu

end YMCS.Torus.WilsonLoop.Time
