import LoopMarkedLowestRow
import LoopMarkedCrossExact

/-!
# Arbitrary even first order in the physical integral, with all external powers retained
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

def Below (s : Scale l m H) (ε δ : ℝ) (x : J → ℂ) (d : ℕ)
    (T : TwoFields.Mixed l M J) : Prop :=
  ∀ X ∈ Gibbs.box (Free l M) (δ/ε), ∀ j < d, piece s ε x T j X = 0

theorem Below.scale {d : ℕ} {x : J → ℂ} {T : TwoFields.Mixed l M J}
    (h : Below s ε δ x d T) (z : ℝ) : Below s ε δ x d (z • T) := by
  intro X hX j hj
  rw [piece_scale,h X hX j hj,mul_zero]

def ReadsLeading (s : Scale l m H) (E : Branch l M β₀ τ D) (e : AngleSlot M ↪ J)
    (t b : ℝ) (G : Field (fine l M) → ℂ) (ε δ : ℝ)
    (A : Fin n → TwoFields.Mixed l M J) (T : TwoFields.Mixed l M J)
    (d : ℕ) (Y : AbsoluteSeries.A (J →₀ ℕ)) : Prop :=
  ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1, Below s ε δ x d T →
    ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → (∀ i, x (e i) = v i) → ∀ K : CoreForm E t v,
    LogRead (δ/ε) (biased s A E t G ε δ x K) (fun X => BoundMarks.value s ε X x T) 1
      (partition (δ/ε) (piece s ε x T d) + Evaluation.test (character x hx) Y)

include u c in
theorem leading_reserved [Countable J] {d₀ : ℕ} (odd : Odd (d₀+1)) (src : ExactSource s E t b ε δ G)
    (a : ∀ x, incident p A q hσ x ≤ quota s/2)
    (small : 2*Real.exp 8 * cost (joint p hσ o) T / quota s ≤ 1) :
    ∃ Y : AbsoluteSeries.A (J →₀ ℕ),
      cost (outgoing p hσ o) Y ≤ 2*Real.exp 8*cost (joint p hσ o) T / quota s *
        (High.expense δ (d₀+2) * ε^(d₀+2)) ∧ ReadsLeading s E e t b G ε δ A T d₀ Y := by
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
  obtain ⟨Y,g,hY⟩ := lowest_row Q V (costed s p A q σ) (costed s p R q₁ σ) (shrink_spare P quota_one (quota_fits d) ⟨d.tilt,d.room⟩)
    (shrink_row P quota_one (quota_fits d) _ (TwoFields.joint_row s pts F w d.toTuning)) wf wt odd hσ (scaledSite l o)
    (fun a => BoundMarks.base p q₁ a) (k:ℂ) (kn.trans_le small)
  rw [kn] at g
  refine ⟨Y,g,?_⟩
  intro x hx quiet v hv matchV K
  obtain ⟨j,eq⟩ := h v hv
  obtain ⟨r₀,m₀⟩ := eq K
  have co : Conversion.coord (unitPoint v j) = x ∘ e := by
    funext i
    rw [Conversion.coord,unitPoint,Occurrence.point,Function.comp_apply,matchV]
  have u₀ := hY x hx (by
    intro X hX j₀ h₀
    have e := target_piece s Q p σ (k⁻¹ • T) o x j₀ X hX
    exact e.trans ((quiet.scale k⁻¹) X hX j₀ h₀))
  have l₀ : partition (P.δ/P.t) (piece s P.t x T d₀) =
      (k:ℂ) * partition (Q.δ/Q.t)
        (grain (letter s p R q₁ σ) Q ((costed s p R q₁ σ).eval x) d₀) := by
    unfold partition
    rw [← integral_const_mul]
    refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple)
      (High.cap_pos P)).full.mono ?_)
    intro X hX
    have h := target_piece s Q p σ (k⁻¹ • T) o x d₀ X hX
    exact (congrArg (fun T₁ => piece s P.t x T₁ d₀ X) back.symm).trans
      ((piece_scale s k P.t x (k⁻¹ • T) d₀ X).trans (congrArg ((k:ℂ) * ·) h.symm))
  rw [l₀]
  refine u₀.transfer (div_pos (P.tp.trans_le P.td) P.tp) _ r₀ ?_ ?_
  · intro X hX
    rw [biased,m₀ X hX,co,base,show V.eval x = _ from ordinary_eval s pts F e f c x,
      read_all s Q p A q σ hσ wf x hx X hX,mul_assoc]
    rfl
  · intro X hX
    have z := one_target s Q p σ (k⁻¹ • T) o x X hX
    exact (congrArg (BoundMarks.value s P.t X x) back.symm).trans
      ((read_scale s (k⁻¹ • T) k P.t x X).trans (congrArg ((k:ℂ) * ·) z.symm))


#print axioms Below.scale
#print axioms leading_reserved
end YMCS.Torus.WilsonLoop.Marked
