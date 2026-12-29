import LoopMarkedApply

/-!
# Restoring the incident price in the actual weighted response

No rescaling of the distributed marked source is required in this step.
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

theorem Represents.scale {Y : AbsoluteSeries.A (J →₀ ℕ)}
    (h : Represents s E e t b G ε δ A T Y) (k : ℝ) :
    Represents s E e t b G ε δ A (k • T) (k • Y) := by
  intro x hx v hv m K
  obtain ⟨w,d⟩ := h x hx v hv m K
  refine ⟨w,?_⟩
  rw [map_smul,d,Complex.real_smul]
  unfold response
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by dsimp only; rw [read_scale,mul_left_comm]

theorem rescale {κ : Type} [AddCommMonoid κ]
    (w : Weight κ) (F : AbsoluteSeries.A κ) :
    ∃ k : ℝ, 0 ≤ k ∧ k = 2*Real.exp 8*cost w F ∧
      Real.exp 8 * cost w (k⁻¹ • F) ≤ 1/2 ∧ k • (k⁻¹ • F) = F := by
  by_cases h : F = 0
  · subst F
    exact ⟨0,le_rfl,by simp [zeroCost],by simp [zeroCost],by simp⟩
  have a := (norm_pos_iff.mpr h).trans_le (boundNorm w F)
  have n : 0 < 2*Real.exp 8*cost w F := by positivity
  refine ⟨_,n.le,rfl,?_,smul_inv_smul₀ n.ne' F⟩
  rw [scaleCost,abs_of_pos (inv_pos.mpr n)]
  exact le_of_eq (by field_simp)

include u c in
theorem marked [Countable J] (d : ExactSource s E t b ε δ G)
    (a : ∀ x, incident p A q hσ x ≤ 1/2) :
    ∃ Y : AbsoluteSeries.A (J →₀ ℕ),
      cost (outgoing p hσ o) Y ≤ 2*Real.exp 8*cost (joint p hσ o) T *
        (1048576*ε/δ)^2 ∧ Represents s E e t b G ε δ A T Y := by
  obtain ⟨P,ht,hd,r,d⟩ := signed s E d
  obtain ⟨k,hk,eq,costT,back⟩ := rescale (joint p hσ o) T
  obtain ⟨Y,wY,f⟩ := small_mark p e u c hσ A q (k⁻¹ • T) o d r a costT
  rw [← ht,← hd,← eq]
  refine ⟨k • Y,?_,?_⟩
  · rw [scaleCost,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left wY hk
  · have y := Represents.scale e A _ f k
    rwa [back] at y

#print axioms Represents.scale
#print axioms rescale
#print axioms marked
end YMCS.Torus.WilsonLoop.Marked
