import WilsonPlaceMatrix
/-!
# Equality of mixed limiting entries at eventually matching spatial displacements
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


variable {a : ℕ → ℕ → ℕ} {v : ∀ i, ℕ → Plane.Base (lattice l M i)}
  {φ : ℕ → ℕ} {W : ℕ → ℕ → ℝ → ℂ}
  (r : MatrixLimit (lattice l M ∘ φ) (levelβ l β ∘ φ) k
    (fun j => family l M a v (φ j)) θ W)

include r in
theorem MatrixLimit.displace (p q p' q' : ℕ)
    (d : ∀ᶠ j in atTop, a (φ j) p = a (φ j) p' ∧ a (φ j) q = a (φ j) q' ∧
      v (φ j) p - v (φ j) q = v (φ j) p' - v (φ j) q')
    (e : s ∈ Set.Ioo (0:ℝ) 1) :
    W p q s = W p' q' s := by
  have y := (r.data 0).prices.samples s
  refine tendsto_nhds_unique ((r.samples p q _ e _ y).congr' ?_)
    (r.samples p' q' _ e _ y)
  filter_upwards [d] with j z
  dsimp only [mix,family,Function.comp_apply]
  rw [displacement,displacement (v (φ j) p') (v (φ j) q'),z.1,z.2.1,z.2.2]

include r in
theorem MatrixLimit.displaced_self (p q : ℕ)
    (d : ∀ᶠ j in atTop, a (φ j) p = a (φ j) q)
    (e : s ∈ Set.Ioo (0:ℝ) 1) : W p p s = W q q s :=
  r.displace p p q q (d.mono (fun _ g => ⟨g,g,by rw [sub_self,sub_self]⟩)) e

#print axioms MatrixLimit.displace
#print axioms MatrixLimit.displaced_self
end YMCS.Torus.WilsonLoop.Profile
