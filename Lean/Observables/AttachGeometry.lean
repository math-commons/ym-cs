import AttachSeries

/-!
# Paying for the spatial extent of a marked row
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Rows
open YMCS.Vertices YMCS.CountableRows Real Torus Torus.Vacuum
variable {ι α η Y : Type} {n : ℕ}
variable (V : Input ι α Colour.Triple ℂ) (W : Input ι η Colour.Triple ℂ)
    (g : η → Fin n) (P : Parameters)

variable [PseudoMetricSpace Y]
variable (p : ι → Y) (q : Fin n → Y) (D : α → ℝ) (d : η → ℝ)
    (v : α → ℂ) (w : η → ℂ) (σ : ℝ)

structure Plain : Prop where
  nn : ∀ a, 0 ≤ D a
  diam : ∀ a, ∀ i ∈ V.S a, ∀ j ∈ V.S a, dist (p i) (p j) ≤ D a
  cost : ∀ a, ‖v a‖ * exp (σ*D a) ≤ 1

structure Placed : Prop where
  nn : ∀ a, 0 ≤ d a
  reach : ∀ a, ∀ i ∈ W.S a, 2 * dist (p i) (q (g a)) ≤ d a
  cost : ∀ a, ‖w a‖ * exp (σ*d a) ≤ 1

lemma reach_added (h : Placed W g p q d w σ) (a : η) (x : ι ⊕ Fin n)
    (hx : x ∈ (attach V W g).S (.inr a)) :
    2 * dist (Sum.elim p q x) (q (g a)) ≤ d a := by
  rcases mem_insert.mp hx with rfl | u
  · simpa [right] using h.nn a
  obtain ⟨i,m,rfl⟩ := mem_map.mp u
  exact h.reach a i m

theorem spaced (a : Plain V p D v σ) (b : Placed W g p q d w σ) (R : ℝ)
    (apart : ∀ i j, i ≠ j → R ≤ dist (q i) (q j)) :
    TagStep.Spacing (attach V W g).S right (Sum.elim p q) (Sum.elim D d) R := by
  refine ⟨?_,?_,apart⟩
  · rintro (i|i)
    · exact a.nn i
    · exact b.nn i
  rintro (i|i) x hx y hy
  · obtain ⟨j,e,rfl⟩ := mem_map.mp hx
    obtain ⟨k,f,rfl⟩ := mem_map.mp hy
    exact a.diam i j e k f
  have h := reach_added V W g p q d w σ b i x hx
  have k := reach_added V W g p q d w σ b i y hy
  refine (dist_triangle_right _ _ (q (g i))).trans ?_
  change _ ≤ d i
  linarith

theorem attached_cost (a : Plain V p D v σ) (b : Placed W g p q d w σ) :
    ∀ x, ‖Sum.elim v w x‖ * exp (σ * Sum.elim D d x) ≤ 1 := by
  rintro (i|i)
  · exact a.cost i
  · exact b.cost i

#print axioms reach_added
#print axioms spaced
#print axioms attached_cost

end YMCS.Marked.Rows
