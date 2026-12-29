import WilsonCubicSpectrum
/-!
# Unequal contours in the same thermal expectation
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
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}

open Time YMCS.Marked
open scoped ComplexOrder
variable (e : EvenBox N) (f : 1 ≤ β) (C : ℕ → Spatial N)
    {A : Type} [Fintype A] (L : A → ℕ) (x : A → ℤ)


def across (β : ℝ) (k : ℕ) (X Y : Spatial N) (u : ℤ) :=
  expectation β k (fun U => Y.value U * (insertion X u).fn U) /
    (shapeMean β k X.toContour * shapeMean β k Y.toContour)

lemma across_diag (X : Spatial N) (u : ℤ) :
    across β k X X u = normalized β k X u := by
  rw [across,normalized,ridge_eq,sq]

def tagged (i : ℕ) : Tape ℤ := [(0,i)]

lemma tagged_front (i : ℕ) {u : ℤ} (a : 0 ≤ u) (b : u+u < (N 2).val) :
    Front N (move u (tagged i)) := by
  simp [Front,tagged,move,retime]
  exact ⟨a,b⟩

lemma tagged_reverse (i : ℕ) : reverse (tagged i) = tagged i :=
  by simp [tagged,reverse,retime]

lemma tagged_value (i : ℕ) (u : ℤ) (U : Field N) :
    read C (move u (tagged i)) U = (insertion (C i) u).fn U :=
  by simp [move,retime,tagged]

lemma tagged_zero (i : ℕ) (U : Field N) : read C (tagged i) U = (C i).value U :=
  by simpa [insertion_zero] using tagged_value C i 0 U

lemma tagged_mean (i : ℕ) :
    Time.moment β k C (tagged i) = shapeMean β k (C i).toContour :=
  congrArg _ (funext (tagged_zero C i))

lemma anti (i j : ℕ) (u v : ℤ) :
    pair β k C (move v (tagged j)) (move u (tagged i)) =
      expectation β k (fun U => (C j).value U * (insertion (C i) ((u+v:ℤ):Stamp N)).fn U) := by
  rw [pair_move,add_comm,pair_eq,tagged_reverse]
  simp_rw [tagged_zero,tagged_value]

#print axioms across
#print axioms across_diag
#print axioms tagged_value
#print axioms anti
end YMCS.Torus.WilsonLoop.Profile
