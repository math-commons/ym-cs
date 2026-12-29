import CloverShellConfine
/-! The overlap count is the cardinality of a difference set. This retains multiplicity savings for large patches. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}

variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

def collisions (W Q : Finset (Site N)) :=
  (W ×ˢ Q).image fun p => p.1 - p.2

lemma collision_size (W Q : Finset (Site N)) :
    (collisions W Q).card ≤ W.card * Q.card := by
  exact card_image_le.trans (card_product _ _).le

lemma confined_few (b : confined Q f) (W : Finset (Site N)) :
    Few (W : Set (Site N)) (collisions W Q) f := by
  intro v a
  refine push_detached (confined_iff.mp b) ?_
  intro x hx h
  exact a (mem_image.mpr ⟨(x,x-v),mem_product.mpr ⟨hx,h⟩,by dsimp; abel⟩)

lemma confined_relax (b : confined P f) (β : ℝ) (W : Finset (Site N)) :
    confined (P ∪ wings W) (relax W β f) := by
  intro v a
  rw [mem_union,not_or] at a
  exact relax_away (wings_clear a.2) β (b v a.1)

lemma confined_delta (b : confined P f) (β : ℝ) (W : Finset (Site N)) :
    confined (P ∪ wings W) (fun U => f U-relax W β f U) := by
  intro v a
  exact detached_sub (b v (fun j => a (mem_union_left _ j))) (confined_relax b β W v a)

end YMCS.Marked.Shell
end
