import WilsonPlaceOpen
/-!
# Mixed finite-size and displaced Wilson squares with arbitrary sequences of spatial anchors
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

open Bridge Time YMCS.Marked
open scoped ComplexOrder
variable {a' : ℕ} {y x v : Plane.Base N}


def family (l : ℕ+) (M : Shape) (a : ℕ → ℕ → ℕ)
    (v : ∀ i, ℕ → Plane.Base (lattice l M i)) (i p : ℕ) :=
  atPlace (v i p) (a i p)

theorem Setup.positions (u : Setup l M h β k t θ)
    (a : ℕ → ℕ → ℕ) (v : ∀ i, ℕ → Plane.Base (lattice l M i))
    (d : ∀ p, ∀ᶠ i in atTop, 0 < a i p ∧ sideRatio l h i (a i p) ≤ t) :
    ∃ (φ : ℕ → ℕ) (W : ℕ → ℕ → ℝ → ℂ), StrictMono φ ∧
      MatrixLimit (lattice l M ∘ φ) (levelβ l β ∘ φ) k
        (fun j => family l M a v (φ j)) θ W := by
  have z : MixedData (lattice l M) (levelβ l β) k (family l M a v) θ atTop :=
    fun p => u.placed (fun i => a i p) (fun i => v i p) (d p)
  exact z.select u.small

theorem Setup.anchors (u : Setup l M h β k t θ)
    (w : ℕ → ℝ) (c : ∀ p, w p ∈ Set.Ioc 0 t)
    (v : ∀ i, ℕ → Plane.Base (lattice l M i)) :
    ∃ (φ : ℕ → ℕ) (W : ℕ → ℕ → ℝ → ℂ), StrictMono φ ∧
      MatrixLimit (lattice l M ∘ φ) (levelβ l β ∘ φ) k
        (fun j => family l M (fun i p => side l h (w p) i) v (φ j)) θ W := by
  refine u.positions _ _ ?_
  intro p
  filter_upwards [positive_side u.scale u.live (c p).1] with i g
  exact ⟨g,(ratio_le _ (c p).1 u.live _).trans (c p).2⟩

#print axioms family
#print axioms Setup.positions
#print axioms Setup.anchors
end YMCS.Torus.WilsonLoop.Profile
