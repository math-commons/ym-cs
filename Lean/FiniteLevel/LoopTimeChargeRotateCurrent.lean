import LoopTimeChargePairCurrent
/-!
# Color response readings on the original spatial winding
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

lemma spatial_count (N : Shape) :
    ((N ∘ cycle) 2).val = ((N 1).val-1)+1 :=
  (Nat.sub_add_cancel (show 1 ≤ (N 1).val by exact (N 1).pos)).symm

def observedCurrent (β : ℝ) (k m : ℕ) (s t : Stamp N) :=
  pairCurrent (spatial_count N) β k m (onAxis N t) (onAxis N s)

theorem observed_screening {β : ℝ} (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ)
    {s t : Stamp N} (b : s ≠ t) :
    |m * (moment β k (Spatial.winding N 1) s t (wilsonPoly m) (wilsonPoly m)).re +
      observedCurrent β k m s t| ≤ Real.exp 4 / Real.sqrt ((N 1).val/β) := by
  have a : onAxis N t ≠ onAxis N s := fun h => b (congrArg Prod.fst h.symm)
  have u := pair_screening (spatial_count N) (fun j => d (cycle j)) p k m a rfl
  have z : (((N 1).val-1:ℕ):ℝ)+1 = ((N 1).val:ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ (N 1).val from (N 1).pos))
  rw [z] at u
  rw [rotated (spatial_count N)]
  exact u

def responseSample (G : Grid I) (k m : ℕ) (t : ℝ≥0) (j : I) :=
  observedCurrent (N:=G.box j) (G.beta j) k m 0 (G.round j t)

lemma current_error (d : G.Grows f) (a : Winds G f i) (k m : ℕ) (p : 0 < t) :
    ∀ᶠ j in f, |m * (sampled G k i t (wilsonPoly m) (wilsonPoly m) j).re +
       responseSample G k m t j| ≤ Real.exp 4 / Real.sqrt (lengthOverBeta G j) := by
  filter_upwards [d.even,d.thermal,a,separated_dates d p] with j y b r s
  rw [sampled,r]
  exact observed_screening y b k m s

end Charge

#print axioms Charge.spatial_count
#print axioms Charge.observed_screening
#print axioms Charge.current_error

end YMCS.Torus.WilsonLoop.Time
