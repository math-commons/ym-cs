import LoopMarkedShift

/-!
# Exact fourth-corner comparison with a general distributed family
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

include u c in
theorem shift_reserved [Countable J] (src : ExactSource s E t b ε δ G)
    (a : ∀ x, incident p A q hσ x ≤ quota s/2)
    (d : Real.exp 8 * (∑ i, cost (joint p hσ o) (T i)) ≤ quota s/2)
    (hy : |y| ≤ 1) (hk : |k| ≤ 1) (hz : |z| ≤ 1) :
    ∃ Y : AbsoluteSeries.A (J →₀ ℕ),
      cost (outgoing p hσ o) Y ≤ (|z| + |y| * |k|) * (1048576*ε/δ)^2 ∧
      ReadsShift s E e t b G ε δ (blend B 1 y A) (blend B 1 0 A)
        (blend U k z T) (blend U k 0 T) Y := by
  obtain ⟨P,ξ,F,rfl,rfl,g,w,h⟩ := src
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let q₁ : Fin j → Site (fine l M) := fun _ => o
  let Q := shrink P quota_one (quota_fits g)
  have wf := distributed_shrink s P p A q hσ quota_one (quota_fits g) g.radius a
  have wt := target_shrink s P p T q₁ hσ quota_one (quota_fits g) g.radius d
  let pts := TwoFields.corners l M
  have f (i : AngleSlot M) : TwoFields.whereAt p (e i) = TwoFields.whereAt pts i := by
    simp only [TwoFields.whereAt,pts,u]
  let V := ordinary s pts F e f c
  have rn (x : ℝ) : ‖(x:ℂ)‖ = |x| := Complex.norm_real _ |>.trans (Real.norm_eq_abs _)
  obtain ⟨Y,l₁,hY⟩ := double_row Q V (costed s p A q σ) (costed s p T q₁ σ)
    (shrink_spare P quota_one (quota_fits g) ⟨g.tilt,g.room⟩)
    (shrink_row P quota_one (quota_fits g) _ (TwoFields.joint_row s pts F w g.toTuning)) wf wt
    (fun i => B i.1) (fun i => U i.1) y k z
    ((rn y).trans_le hy) ((rn k).trans_le hk) ((rn z).trans_le hz) hσ (scaledSite l o)
    (fun i => BoundMarks.base p q₁ i)
  rw [rn,rn,rn] at l₁
  refine ⟨Y,l₁,?_⟩
  intro x hx v hv matchV K
  obtain ⟨i,eq⟩ := h v hv
  obtain ⟨r₀,m₀⟩ := eq K
  have co : Conversion.coord (unitPoint v i) = x ∘ e := by
    funext i
    rw [Conversion.coord,unitPoint,Occurrence.point,Function.comp_apply,matchV]
  have m₁ : ∀ X ∈ Gibbs.box (Free l M) (Q.δ/Q.t),
      signedPacket K G Q.t (Q.δ/Q.t) X =
        signedPacket K G P.t (P.δ/P.t) 0 *
          Complex.exp (source (TwoFields.input s pts F) Q (V.eval x) X) := by
    intro X hX
    change signedPacket K G P.t (P.δ/P.t) X = _
    rw [show V.eval x = _ from ordinary_eval s pts F e f c x, m₀ X hX, co]
    rfl
  obtain ⟨v₁,v₀,h₁,h₀,r⟩ := hY x hx
  refine ⟨v₁,v₀,blend_transfer p hσ A q T o B U y k z V wf wt x hx r₀ m₁ h₁,
    blend_transfer p hσ A q T o B U 0 k 0 V wf wt x hx r₀ m₁ ?_,r⟩
  simpa only [Complex.ofReal_zero] using h₀

#print axioms shift_reserved
end YMCS.Torus.WilsonLoop.Marked
