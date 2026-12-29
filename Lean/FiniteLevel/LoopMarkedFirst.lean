import LoopMarkedPiece

/-!
# Retaining the order-one unmarked source from the same signed identity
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
variable {l : ℕ+} {M : Shape} {n : ℕ} {J : Type} {m H σ τ β₀ t b ε δ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (A : Fin n → TwoFields.Mixed l M J) (q : Fin n → Site (fine l M))
    (T : TwoFields.Mixed l M J) (o : Site (fine l M))
    {P : Parameters}



abbrev First (l : ℕ+) (M : Shape) :=
  (AngleSlot M → ℂ) → Modes l M → ℂ

def unmarkedFirst (s : Scale l m H) (P : Parameters)
    (F : TwoFields.Source l M (AngleSlot M)) : First l M :=
  fun x => grain (TwoFields.input s (TwoFields.corners l M) F) P
    (TwoFields.factors s (TwoFields.corners l M) x) 1

def ExactFirst (s : Scale l m H) (E : Branch l M β₀ τ D) (t b ε δ : ℝ)
    (G : Field (fine l M) → ℂ) (O : First l M) : Prop :=
  ∃ (P : Parameters) (ξ : ℝ) (F : TwoFields.Source l M (AngleSlot M)),
    P.t = ε ∧ P.δ = δ ∧ TwoFields.Coarse.Ready s ξ P ∧
    TwoFields.Anchors s (TwoFields.corners l M) ξ F ∧ O = unmarkedFirst s P F ∧
    ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → ∃ j : ∀ i, |v i| ≤ 1,
    ∀ K : CoreForm E t v, signedPacket K G P.t (P.δ/P.t) 0 ≠ 0 ∧
    ∀ X ∈ Gibbs.box (Free l M) (P.δ/P.t), signedPacket K G P.t (P.δ/P.t) X =
      signedPacket K G P.t (P.δ/P.t) 0 * Complex.exp
        (∑' a, TwoFields.factors s (TwoFields.corners l M) (Conversion.coord (unitPoint v j)) a *
          (TwoFields.input s (TwoFields.corners l M) F).term P X a)

lemma choose_first (src : ExactSource s E t b ε δ G) :
    ∃ O, ExactFirst s E t b ε δ G O := by
  obtain ⟨Q,k,F,r,u,d,a,h⟩ := src
  exact ⟨_,Q,k,F,r,u,d,a,rfl,h⟩

lemma ExactFirst.source {O : First l M} (r : ExactFirst s E t b ε δ G O) :
    ExactSource s E t b ε δ G := by
  obtain ⟨Q,k,F,r,u,d,a,_,h⟩ := r
  exact ⟨Q,k,F,r,u,d,a,h⟩

def approx (s : Scale l m H) (ε δ : ℝ) (x : J → ℂ)
    (O : Modes l M → ℂ) :=
  partition (δ/ε) (fun X =>
    piece s ε x T 2 X + (O X + pieces s A ε x 1 X) * piece s ε x T 1 X +
    (piece s ε x T 1 X)^2 / 2)

def ReadsCross (s : Scale l m H) (E : Branch l M β₀ τ D) (e : AngleSlot M ↪ J)
    (t b : ℝ) (G : Field (fine l M) → ℂ) (ε δ : ℝ)
    (A : Fin n → TwoFields.Mixed l M J) (T : TwoFields.Mixed l M J)
    (O : First l M) (Y : AbsoluteSeries.A (J →₀ ℕ)) : Prop :=
  ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1,
    ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → (∀ i, x (e i) = v i) → ∀ K : CoreForm E t v,
    LogRead (δ/ε) (biased s A E t G ε δ x K) (fun X => BoundMarks.value s ε X x T) 1
      (approx A T s ε δ x (O (x ∘ e)) + Evaluation.test (character x hx) Y)

#print axioms choose_first
#print axioms ExactFirst.source
end YMCS.Torus.WilsonLoop.Marked
