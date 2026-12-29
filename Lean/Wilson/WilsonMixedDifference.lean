import WilsonMixedSchwarz
/-!
# An exact difference bound for unequal contours at all interior dates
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


include e f g h in
theorem mixedDiff (a b c : ℤ)
    (u : 0 ≤ a ∧ a+a < (N 2).val)
    (v : 0 ≤ b ∧ b+b < (N 2).val)
    (w : 0 ≤ c ∧ c+c < (N 2).val) :
    ‖across β k (C i) (C j) (a+b) - across β k (C i) (C j) (a+c)‖^2 ≤
      normAt β k (C i) (a+a) *
       (normAt β k (C j) (b+b)+normAt β k (C j) (c+c)
          - normAt β k (C j) (b+c) - normAt β k (C j) (c+b)) := by
  have z := variation (mixedMatrix (k:=k) e f C ![i,j,j] ![a,b,c] (Or.inl rfl)
    (by intro p; fin_cases p; exact u; exact v; exact w)
    (by intro p; fin_cases p; exact g; exact h; exact h))
  simpa [across_re e f] using z

#print axioms mixedDiff
end YMCS.Torus.WilsonLoop.Profile
