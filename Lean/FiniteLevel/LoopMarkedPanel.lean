import LoopMarkedInkError
/-!
# A bounded multilinear rule for any ordered product of Wilson traces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable

open scoped Matrix.Norms.L2Operator
open Matrix
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}

structure Rule (n : ℕ) where
  fn : (Fin n → Block) → ℂ
  unit : ∀ D, (∀ i, ‖D i‖ ≤ 1) → ‖fn D‖ ≤ 1
  add : ∀ (z : ℂ) (A B C : Fin n → Block) (i : Fin n),
    A i = B i + z • C i → (∀ j, j ≠ i → A j = B j ∧ B j = C j) →
    fn A = fn B + z*fn C

def ordinary (n : ℕ) : Rule n := ⟨Ink.closure,Ink.bound,Ink.linear⟩

variable (p : Rule n) (q : Rule m)

abbrev low (D : Fin (n+m) → Block) : Fin n → Block :=
  D ∘ Fin.castAdd m
abbrev high (D : Fin (n+m) → Block) : Fin m → Block :=
  D ∘ Fin.natAdd n

def Rule.combine : Rule (n+m) where
  fn D := p.fn (low D) * q.fn (high D)
  unit D d := (norm_mul _ _).le.trans (mul_le_one₀
    (p.unit _ (fun _ => d _)) (norm_nonneg _) (q.unit _ (fun _ => d _)))
  add z A B C i a h := by
    induction i using Fin.addCases with
    | left i =>
      have k (j : Fin m) := h (Fin.natAdd n j) (by intro e; have he := congrArg Fin.val e; simp only [Fin.val_natAdd, Fin.val_castAdd] at he; omega)
      have u : high A = high B := funext fun j => (k j).1
      have v : high B = high C := funext fun j => (k j).2
      rw [p.add z (low A) (low B) (low C) i a (fun j y =>
        h (Fin.castAdd m j) (by intro e; have he := congrArg Fin.val e; exact y (Fin.ext he))),u,v]
      ring
    | right i =>
      have k (j : Fin n) := h (Fin.castAdd m j) (by intro e; have he := congrArg Fin.val e; simp only [Fin.val_natAdd, Fin.val_castAdd] at he; omega)
      have u : low A = low B := funext fun j => (k j).1
      have v : low B = low C := funext fun j => (k j).2
      rw [q.add z (high A) (high B) (high C) i a (fun j y =>
        h (Fin.natAdd n j) (by
          intro e
          have he := congrArg Fin.val e
          simp only [Fin.val_natAdd] at he
          omega)),u,v]
      ring

#print axioms Rule
#print axioms ordinary
#print axioms Rule.combine
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
