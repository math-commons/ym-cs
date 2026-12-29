import WeaveBound
/-!
# Control all insertions from a finite alphabet of unmarked transfer steps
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


variable {L : Type} {T : L → Mat I} {s : ℕ}

lemma letters (a : Run (fun X => ∃ i, T i = X) n 0 A) :
    ∃ f : Fin n → L, A = rprod (fun i => T (f i)) := by
  generalize e : 0 = k at a
  induction a with
  | empty => exact ⟨Fin.elim0,rfl⟩
  | @step B X n s p x ih =>
    obtain ⟨i,rfl⟩ := p
    obtain ⟨f,h⟩ := ih e
    refine ⟨Fin.snoc f i,?_⟩
    simp only [rprod_snoc,Fin.snoc_last,Fin.snoc_castSucc,h]
  | mark => omega

lemma from_menu [Fintype L] [Nonempty L] {K : ℝ} (r : ∀ i, ∃ j, T j = (T i)ᴴ)
    (base : ∀ f : Fin (n+n) → L, ‖trace (rprod (fun i => T (f i)))‖ ≤ K)
    (a : Run (fun X => ∃ i, T i = X) (n+n) s A) : ‖trace A‖ ≤ K := by
  obtain ⟨i,_,h⟩ := univ.exists_max_image (fun j => ‖T j‖) univ_nonempty
  refine a.contract ?_ (norm_nonneg (T i)) ?_ ?_
  · rintro _ ⟨j,rfl⟩
    exact r j
  · rintro _ ⟨j,rfl⟩
    exact h j (mem_univ _)
  · intro X b
    obtain ⟨f,rfl⟩ := letters b
    exact base f

#print axioms letters
#print axioms from_menu

end Interlace
end YMCS.Torus.WilsonLoop.Time
