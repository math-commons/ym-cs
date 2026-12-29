import LoopMarkedLogPhysical

/-!
# Inherited marked logarithm after the whole joint substitution
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))

theorem read_log (src : ExactSource s E t b ε δ G)
    (w : Allows p hσ a S ξ) {Y : Series J}
    (h : ReadsLog s E e t b G ε δ (fun i => pull S (still ∘ S) (F i))
      (pull S (still ∘ S) R) Y) :
    ReadsLog s E e t b G ε δ (fun i => subst (F i) S) (subst R S) Y := by
  intro x hx v hv m K
  obtain ⟨hε,hδ,_⟩ := physical_disc src
  refine (h x hx v hv m K).transfer (div_pos hδ hε) 1 one_ne_zero ?_ ?_
  · intro X hX
    rw [one_mul,biased,biased,all_values,all_values]
    simp only [fun i => read_pull p hσ a S (F i) src w X hX x hx]
  intro X hX
  rw [one_mul,read_pull p hσ a S R src w X hX x hx]

def ticket (ξ : ℝ) :=
  2 * Real.exp 8 * (cost (incoming hσ a o) R * (2*ξ))

include u c in
theorem log_inherited [Countable J]
    (src : ExactSource s E t b ε δ G)
    (h : 0 ≤ ξ) (w : Allows p hσ a S ξ)
    (loc : ∀ x, demand hσ a F q x * (2*ξ) ≤ 1/2)
    (small : ticket hσ a R o ξ ≤ 1) :
    ∃ Y : Series J,
      cost (outgoing p hσ o) Y ≤ ticket hσ a R o ξ * (1048576*ε/δ)^2 ∧
      ReadsLog s E e t b G ε δ (fun i => subst (F i) S) (subst R S) Y := by
  have z := Allows.eligible p hσ a S h w
  have t := mul_nonneg zero_le_two h
  have r : 2 * Real.exp 8 * cost (joint p hσ o) (pull S (still ∘ S) R)
      ≤ ticket hσ a R o ξ :=
    mul_le_mul_of_nonneg_left (pull_price p hσ a S (still ∘ S) R o t z) (by positivity)
  obtain ⟨Y,g,j⟩ := log_marked p e u c hσ (fun i => pull S (still ∘ S) (F i)) q
    (pull S (still ∘ S) R) o src
    (fun x => (pull_local p hσ a S (still ∘ S) F q t z x).trans (loc x)) (r.trans small)
  exact ⟨Y,g.trans (mul_le_mul_of_nonneg_right r (sq_nonneg _)),
    read_log p e hσ a S F R src w j⟩

#print axioms read_log
#print axioms log_inherited
end YMCS.Torus.WilsonLoop.Marked
