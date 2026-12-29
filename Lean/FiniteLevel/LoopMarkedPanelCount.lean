import LoopMarkedPanelWords
/-!
# Occupancy and matrix-entry prices with repeated contacts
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


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val) (p : Rule n)
    (D : Fin n → Block) (F : Series (Fin m))
open NormedSpace
variable {t b : ℝ} (C : Fin n → Chart N t b) {v : AngleSlot N → ℝ}
    (hb : b ≤ 1) (hv : ‖v‖ ≤ b) (T K : Series (Var N m))
variable {l : ℕ+} {σ ρ : ℝ} {hσ : 0 ≤ σ} {q : Fin m → Site N}
    {G G₁ : Field N → ℂ}

def tagCost (d : ℕ+) (B : ℝ) := d.val*(4*B)
def sheets i := C (slot (labels g) i)

lemma copies_all (u : Fin n → Axis) (o : Fin n → Site N)
    (h : Multiplicity o u ρ) :
    Multiplicity (o ∘ slot (labels g)) (u ∘ slot (labels g)) (tagCost d ρ) := by
  intro j x
  let A := hitsAxis (o ∘ slot (code n)) (u ∘ slot (code n)) j x
  have k : hitsAxis (o ∘ slot (labels g)) (u ∘ slot (labels g)) j x =
      (A ×ˢ (univ : Finset (Fin d.val))).map g.symm.toEmbedding := by
    ext i
    simp [hitsAxis,slot,labels,A]
  rw [k,card_map,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,mul_comm,tagCost]
  exact mul_le_mul_of_nonneg_left (copies (code n) u o h j x) (by positivity)

lemma price_all (o : Fin n → Site N) (h : MatrixPrice l hσ o C ρ) :
    MatrixPrice l hσ (o ∘ slot (labels g)) (sheets g C) ρ :=
  fun i a c => h (slot (labels g) i) a c

#print axioms copies_all
#print axioms price_all
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

