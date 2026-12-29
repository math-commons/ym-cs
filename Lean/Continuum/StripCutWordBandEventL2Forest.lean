import StripCutWordBandEventL2Jensen
/-! A spatial forest is built by attaching edges at fresh endpoints. A continuous local gauge choice sets every one of these links to the identity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

def Fresh (E : Finset (Plane.Edge N)) (v : Plane.Base N) :=
  ∀ j ∈ E, src j ≠ v ∧ dst j ≠ v

inductive TreeSet (N : Shape) : Finset (Plane.Edge N) → Prop
  | empty : TreeSet N ∅
  | add {E} (j : Plane.Edge N) : TreeSet N E → src j ≠ dst j →
      (Fresh E (src j) ∨ Fresh E (dst j)) → TreeSet N (insert j E)

structure SectionAt (N : Shape) (E : Finset (Plane.Edge N)) where
  frame : Links N → Line N
  cont : Continuous frame
  fixed : ∀ x, ∀ j ∈ E, spin N (frame x) x j = 1

theorem TreeSet.section_exists {E : Finset (Plane.Edge N)} (h : TreeSet N E) :
    Nonempty (SectionAt N E) := by
  induction h with
  | empty => exact ⟨⟨fun _ => 1,continuous_const,by simp⟩⟩
  | @add E j _ n f ih =>
    obtain ⟨a⟩ := ih
    have e (i : Plane.Base N) : Continuous (fun x => a.frame x i) :=
      (continuous_apply i).comp a.cont
    rcases f with r|r
    · let b := fun (x : Links N) (i : Plane.Base N) =>
        if i=src j then a.frame x (dst j)*(x j)⁻¹ else a.frame x i
      refine ⟨⟨b,continuous_pi fun i => ?_,?_⟩⟩
      · by_cases q : i = src j
        · simp only [b,q,ite_true]
          exact (e _).mul (continuous_apply j).inv
        simpa only [b,if_neg q] using e i
      intro x i z
      rcases mem_insert.mp z with rfl|l
      · simp [spin,Bridge.rotate,b,n.symm,mul_assoc]
      simp only [spin,Bridge.rotate,b,if_neg (r i l).1,if_neg (r i l).2]
      exact a.fixed x i l
    let b := fun (x : Links N) (i : Plane.Base N) =>
      if i=dst j then a.frame x (src j)*x j else a.frame x i
    refine ⟨⟨b,continuous_pi fun i => ?_,?_⟩⟩
    · by_cases q : i = dst j
      · simp only [b,q,ite_true]
        exact (e _).mul (continuous_apply j)
      simpa only [b,if_neg q] using e i
    intro x i z
    rcases mem_insert.mp z with rfl|l
    · simp only [spin,Bridge.rotate,b,if_neg n,ite_true,mul_inv_cancel]
    simp only [spin,Bridge.rotate,b,if_neg (r i l).1,if_neg (r i l).2]
    exact a.fixed x i l

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
