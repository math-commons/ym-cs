import WilsonMixedForms
/-!
# The mixed contact majorant needs only the two diagonal bounds
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+}

open Time YMCS.Marked
open scoped ComplexOrder
variable (e : EvenBox N) (f : 1 ≤ β) (C : ℕ → Spatial N)
    {A : Type} [Fintype A] (L : A → ℕ) (x : A → ℤ)

variable {i j : ℕ} {u : ℤ} (g : shapeMean β k (C i).toContour ≠ 0)
  (h : shapeMean β k (C j).toContour ≠ 0)


include e f g h

theorem mixedSection (a : 0 ≤ u) (b : u < (N 2).val) :
    LinkRP.formPositive (fun p q : Fin 2 =>
      across β k (C (![i,j] p)) (C (![i,j] q)) u) := by
  have z := mixedMatrix (k:=k) e f C ![i,j] (fun _ => u/2)
    (d:=u%2) (by omega) (fun _ => ⟨by omega,by omega⟩) (by
      intro p
      fin_cases p
      · exact g
      exact h)
  rw [show u/2+u/2+u%2=u by omega] at z
  exact z

theorem mixedBound (a : 0 ≤ u) (b : u < (N 2).val) :
    ‖across β k (C i) (C j) u‖ ^ 2 ≤ normAt β k (C i) u * normAt β k (C j) u := by
  have z := LinkRP.schwarz (mixedSection e f C g h a b) 0 1
  change ‖across β k (C i) (C j) u‖^2 ≤ (across β k (C i) (C i) u).re *
    (across β k (C j) (C j) u).re at z
  rwa [across_re e f,across_re e f] at z

theorem mixedAdjoint (a : 0 ≤ u) (b : u < (N 2).val) :
    across β k (C j) (C i) u = conj (across β k (C i) (C j) u) :=
  LinkRP.adjoint_entry (mixedSection e f C g h a b) 0 1

#print axioms mixedSection
#print axioms mixedBound
#print axioms mixedAdjoint
end YMCS.Torus.WilsonLoop.Profile
