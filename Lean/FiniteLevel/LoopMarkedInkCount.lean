import LoopMarkedInkState
/-!
# Multiplicity and retained prices of the four-entry alphabet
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
namespace Ink
variable {m n : ℕ}

open NormedSpace
variable (e : Fin m ≃ Fin n × Color × Color)
    (D : Fin n → Block) (F : Series (Fin m))

variable {N : Shape} {t b : ℝ} (C : Fin n → Chart N t b)
    {v : AngleSlot N → ℝ} (hb : b ≤ 1) (hv : ‖v‖ ≤ b)
    (T K : Series (Var N m))

variable {l : ℕ+} {σ ρ : ℝ} {hσ : 0 ≤ σ} {q : Fin m → Site N}
  {G G₁ : Field N → ℂ}

lemma copies (u : Fin n → Axis) (o : Fin n → Site N)
    (h : Multiplicity o u ρ) :
    Multiplicity (o ∘ slot e) (u ∘ slot e) (4*ρ) := by
  intro j x
  have g : hitsAxis (o ∘ slot e) (u ∘ slot e) j x =
      ((hitsAxis o u j x) ×ˢ (univ : Finset (Color × Color))).map e.symm.toEmbedding := by
    ext i
    simp [hitsAxis,slot]
  rw [g,card_map,card_product,card_univ,show Fintype.card (Color × Color) = 4 by decide,
    Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  exact mul_le_mul_of_nonneg_left (h j x) (by norm_num)

lemma copy_price (o : Fin n → Site N) (g : MatrixPrice l hσ o C ρ) :
    MatrixPrice l hσ (o ∘ slot e) (tagsOf e C) ρ := fun i a c => g (slot e i) a c

def code (n : ℕ) : Fin (4*n) ≃ Fin n × Color × Color :=
  Fintype.equivOfCardEq (by simp [Color]; ring)

#print axioms copies
#print axioms copy_price
#print axioms code
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
