import LoopMarkedBlend

/-!
# Applying both real multipliers to the same signed density
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open Slice.ScoreRows.Propagation YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {n j : ℕ} {J : Type} {m H σ τ β₀ t b ε δ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (A : Fin n → TwoFields.Mixed l M J) (q : Fin n → Site (fine l M))
    (T : Fin j → TwoFields.Mixed l M J) (o : Site (fine l M))
    {P : Parameters}


variable (B : Fin n → Prop) (U : Fin j → Prop) (y k z : ℝ)

def ReadsShift (s : Scale l m H) (E : Branch l M β₀ τ D) (e : AngleSlot M ↪ J)
    (t b : ℝ) (G : Field (fine l M) → ℂ) (ε δ : ℝ)
    (A A₀ : Fin n → TwoFields.Mixed l M J) (T T₀ : Fin j → TwoFields.Mixed l M J)
    (Y : AbsoluteSeries.A (J →₀ ℕ)) : Prop :=
  ∀ x : J → ℂ, ∀ hx : ∀ i, ‖x i‖ ≤ 1,
    ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → (∀ i, x (e i) = v i) → ∀ K : CoreForm E t v,
    ∃ d d₀ : ℂ,
      LogRead (δ/ε) (biased s A E t G ε δ x K) (all_values s T ε x) 1 d ∧
      LogRead (δ/ε) (biased s A₀ E t G ε δ x K) (all_values s T₀ ε x) 1 d₀ ∧
      Evaluation.test (character x hx) Y = d - d₀

variable {α : Type} {V : Input (Free l M) α Colour.Triple ℂ}
    (L : Ribbon V (Slice.anchor l M) (TwoFields.whereAt p) σ)
    [LinearOrder (Free l M)]

include hσ in
theorem blend_transfer (w : Distributed (letter s p A q σ) P)
    (a : Target (letter s p T (fun _ => o) σ) P)
    (x : J → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) {v : AngleSlot M → ℝ} {K : CoreForm E t v}
    {d₀ : ℂ} (nz : d₀ ≠ 0)
    (h : ∀ X ∈ Gibbs.box (Free l M) (P.δ/P.t),
      signedPacket K G P.t (P.δ/P.t) X = d₀ * Complex.exp (source V P (L.eval x) X))
    {d : ℂ} (r : LogRead (P.δ/P.t)
      (ground P L (costed s p A q σ) (fun a => B a.1) y x)
      (payload P (costed s p T (fun _ => o) σ) (fun a => U a.1) k z x) 1 d) :
    LogRead (P.δ/P.t) (biased s (blend B 1 y A) E t G P.t P.δ x K)
      (all_values s (blend U k z T) P.t x) 1 d := by
  refine r.transfer (High.cap_pos P) d₀ nz ?_ ?_
  · intro X hX
    have g := read_blend s P p A q σ hσ (w.row _ _) B 1 y x hx X hX
    rw [biased,h X hX,ground,free,mul_assoc]
    rw [← g]
    rfl
  intro X hX
  rw [one_mul,payload,read_blend s P p T _ σ hσ (target_row _ _ a) U k z x hx X hX]

#print axioms blend_transfer
end YMCS.Torus.WilsonLoop.Marked
