import LoopMarkedQuota

/-!
# The actual signed ratio with an enlarged distributed and distinguished allowance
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

include u c in
theorem log_reserved [Countable J] (src : ExactSource s E t b ε δ G)
    (a : ∀ x, incident p A q hσ x ≤ quota s/2)
    (small : 2*Real.exp 8 * cost (joint p hσ o) T / quota s ≤ 1) :
    ∃ Y : AbsoluteSeries.A (J →₀ ℕ),
      cost (outgoing p hσ o) Y ≤ 2*Real.exp 8*cost (joint p hσ o) T / quota s *
        (1048576*ε/δ)^2 ∧ ReadsLog s E e t b G ε δ A T Y := by
  obtain ⟨P,ξ,F,rfl,rfl,d,w,h⟩ := src
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨k,hk,ek,costT,back⟩ := quota_rescale (s:=s) (joint p hσ o) T
  let R : Fin 1 → TwoFields.Mixed l M J := fun _ => k⁻¹ • T
  let q₁ : Fin 1 → Site (fine l M) := fun _ => o
  let Q := shrink P quota_one (quota_fits d)
  have wf := distributed_shrink s P p A q hσ quota_one (quota_fits d) d.radius a
  have wt := target_shrink s P p R q₁ hσ quota_one (quota_fits d) d.radius (by simpa [q₁,R] using costT)
  let pts := TwoFields.corners l M
  have f (i : AngleSlot M) : TwoFields.whereAt p (e i) = TwoFields.whereAt pts i := by
    simp only [TwoFields.whereAt,pts,u]
  let V := ordinary s pts F e f c
  have kn : ‖(k:ℂ)‖ = 2 * Real.exp 8 * cost (joint p hσ o) T / quota s := by
    rw [Complex.norm_real,Real.norm_of_nonneg hk,ek]
  obtain ⟨Y,g,hY⟩ := log_row Q V (costed s p A q σ) (costed s p R q₁ σ) (shrink_spare P quota_one (quota_fits d) ⟨d.tilt,d.room⟩)
    (shrink_row P quota_one (quota_fits d) _ (TwoFields.joint_row s pts F w d.toTuning)) wf wt hσ (scaledSite l o)
    (fun a => BoundMarks.base p q₁ a) (k:ℂ) (kn.trans_le small)
  rw [kn] at g
  refine ⟨Y,g,?_⟩
  intro x hx v hv matchV K
  obtain ⟨j,eq⟩ := h v hv
  obtain ⟨r₀,m₀⟩ := eq K
  have co : Conversion.coord (unitPoint v j) = x ∘ e := by
    funext i
    rw [Conversion.coord,unitPoint,Occurrence.point,Function.comp_apply,matchV]
  refine (hY x hx).transfer (div_pos (P.tp.trans_le P.td) P.tp) _ r₀ ?_ ?_
  · intro X hX
    rw [biased,m₀ X hX,co,base,show V.eval x = _ from ordinary_eval s pts F e f c x,
      read_all s Q p A q σ hσ wf x hx X hX,mul_assoc]
    rfl
  · intro X hX
    have z := one_target s Q p σ (k⁻¹ • T) o x X hX
    exact (congrArg (BoundMarks.value s P.t X x) back.symm).trans
      ((read_scale s (k⁻¹ • T) k P.t x X).trans (congrArg ((k:ℂ) * ·) z.symm))


#print axioms log_reserved
end YMCS.Torus.WilsonLoop.Marked
