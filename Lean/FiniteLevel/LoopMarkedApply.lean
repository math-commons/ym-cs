import LoopMarkedRead

/-!
# Exact anchored estimate at the signed step with simultaneous arbitrary Taylor inputs
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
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

def biased (s : Scale l m H) (A : Fin n → TwoFields.Mixed l M J)
    (E : Branch l M β₀ τ D) (t : ℝ) (G : Field (fine l M) → ℂ)
    (ε δ : ℝ) (x : J → ℂ) {v : AngleSlot M → ℝ} (K : CoreForm E t v) (X : Modes l M) :=
  signedPacket K G ε (δ/ε) X * Complex.exp (all_values s A ε x X)

def Represents (s : Scale l m H) (E : Branch l M β₀ τ D) (e : AngleSlot M ↪ J)
    (t b : ℝ) (G : Field (fine l M) → ℂ) (ε δ : ℝ)
    (A : Fin n → TwoFields.Mixed l M J) (T : TwoFields.Mixed l M J)
    (Y : AbsoluteSeries.A (J →₀ ℕ)) : Prop :=
  ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1,
    ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → (∀ i, x (e i) = v i) → ∀ K : CoreForm E t v,
    partition (δ/ε) (biased s A E t G ε δ x K) ≠ 0 ∧
    Evaluation.test (character x hx) Y =
      response (δ/ε) (biased s A E t G ε δ x K) (fun X => BoundMarks.value s ε X x T)

def outgoing (x : Site (fine l M)) :=
  Marked.anchor (TwoFields.whereAt p) hσ (scaledSite l x)

include u c in
theorem small_mark [Countable J] (d : Packet s E t b G P) (r : P.r = highRadius s)
    (a : ∀ x, incident p A q hσ x ≤ 1/2)
    (w : Real.exp 8 * cost (joint p hσ o) T ≤ 1/2) :
    ∃ Y : AbsoluteSeries.A (J →₀ ℕ), cost (outgoing p hσ o) Y ≤ (1048576*P.t/P.δ)^2 ∧
      Represents s E e t b G P.t P.δ A T Y := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let R : Fin 1 → TwoFields.Mixed l M J := fun _ => T
  let q₁ : Fin 1 → Site (fine l M) := fun _ => o
  have wf := distributed_of_incident s P p A q hσ r a
  have wt := target_of_cost s P p R q₁ hσ r (by simpa [q₁,R] using w)
  have f (i : AngleSlot M) : TwoFields.whereAt p (e i) =
      TwoFields.whereAt (TwoFields.corners l M) i := by
    simp only [TwoFields.whereAt,u]
  obtain ⟨Y,wY,vY⟩ := d e f c hσ (costed s p A q σ) (costed s p R q₁ σ)
    (scaledSite l o) (fun a => BoundMarks.base p q₁ a) wf wt
  refine ⟨Y,wY,?_⟩
  intro x hx v hv same K
  have g := div_pos (P.tp.trans_le P.td) P.tp
  obtain ⟨h,k⟩ := vY x hx v hv same K
  have y := normalize g (biased s A E t G P.t P.δ x K)
    (physical (costed s p A q σ) E t G P x K) (fun X => BoundMarks.value s P.t X x T)
    1 one_ne_zero (fun X hX => by
      rw [one_mul,physical,biased,read_all s P p A q σ hσ wf x hx X hX]) h
  refine ⟨y.1,k.trans (Eq.trans ?_ y.2.symm)⟩
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple) g).full] with X hX
  exact congrArg (_ * ·) (one_target s P p σ T o x X hX)

#print axioms small_mark
end YMCS.Torus.WilsonLoop.Marked
