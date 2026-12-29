import DoubleSwap
import LinearWhitening
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)

lemma flip_other (j : Slice.Free l N) : flip p j ≠ j := by
  intro e
  have h := congrArg (fun x => (p x).2) e
  simp [flip] at h

include hp
lemma other_slot (i j : Slice.Free l N) :
    a.slot i = a.slot j ↔ i = j ∨ i = flip p j := by
  rw [← hp,← hp]
  constructor
  · intro h
    by_cases q : (p i).2 = (p j).2
    · exact .inl (p.injective (Prod.ext h q))
    · right
      apply p.injective
      rw [flip,Equiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · exact h
      change (p i).2 = !(p j).2
      revert q
      cases (p i).2 <;> cases (p j).2 <;> decide
  · rintro (rfl|rfl)
    · rfl
    · rw [flip,Equiv.apply_symm_apply]

theorem Double.pulse_pair (j : Slice.Free l N) (c : Axis) :
    a.diagonalMap l (pulse (a.slot j) c) = pulse j c + pulse (flip p j) c := by
  apply PiLp.ext
  intro i
  change pulse (a.slot j) c (a.slot i) = pulse j c i + pulse (flip p j) c i
  have w := flip_other p j
  by_cases e : i = j
  · subst i
    simp [pulse,w]
  by_cases u : i = flip p j
  · have s := (other_slot a p hp i j).mpr (.inr u)
    rw [s]
    simp [pulse,u,w]
  have y := mt (other_slot a p hp i j).mp (not_or.mpr ⟨e,u⟩)
  simp [pulse,e,u,y]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
