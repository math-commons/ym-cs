import SchurFlux
/-!
# Arbitrary finite chains of Gaussian completions preserve the axial lower bound
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace


open ProbabilityTheory MeasureTheory
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

inductive Ladder : {X E : Type} → [NormedAddCommGroup E] → [InnerProductSpace ℝ E] →
    (X → X → ℝ) → (E → X) → Prop where
  | stop {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {q : X → X → ℝ} {B : E → X}
      (cover : ∀ x, ∃ z, Same q (B z) x) (iso : ∀ v w, q (B v) (B w) = ⟪v,w⟫) :
      Ladder q B
  | step {X Y E G H : Type}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup G] [InnerProductSpace ℝ G]
      {q : X → X → ℝ} {p : Y → Y → ℝ}
      {R : Y → H → X} {B : E → Y}
      (w : Matched q p R) (s : Split G E H) (t : Ladder p B) :
      Ladder q (fun z => R (B (s.low z)) (s.high z))

variable {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : X → X → ℝ} {A : E → X}

theorem Ladder.readout (l : Ladder q A) : Readout q A := by
  induction l with
  | stop a b => exact readout_of_slice a b
  | step w s _ ih => exact w.extend s ih

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : ℕ+} {B : E →L[ℝ] Config L} {m n : ℕ}

theorem Ladder.flux (l : Ladder form B) :
    ((stdGaussian E).map B).map (curvature L) = (law L).map (curvature L) :=
  l.readout.flux

theorem Ladder.lower (l : Ladder form B) (e : L.val = 8*m*n) (u : 0 < m) (v : 2 ≤ n) :
    threshold ≤ (n:ℝ)^6 * ∫ z, observable L n (B z) ∂stdGaussian E :=
  l.readout.lower e u v

#print axioms Ladder.readout
#print axioms Ladder.flux
#print axioms Ladder.lower

end YMCS.Curvature.Block
