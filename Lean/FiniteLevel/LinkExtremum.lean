import LinkFaceBound
/-!
# The maximal marked amplitude can be attained with every source removed
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

abbrev Colored (N : Shape) := Pattern N × Labels N

def MinimalLinks (q : Pattern N → Labels N → ℝ) (s : Pattern N) (l : Labels N) :=
  (∀ t m, q t m ≤ q s l) ∧
    ∀ t m, q s l ≤ q t m → count (occupied l) ≤ count (occupied m)

lemma optimize (q : Pattern N → Labels N → ℝ) :
    ∃ s l, MinimalLinks q s l := by
  let f := fun v : Colored N => q v.1 v.2
  obtain ⟨u,_,p⟩ := univ.exists_max_image f univ_nonempty
  let S := univ.filter fun v => f u ≤ f v
  have h : ∀ v, v ∈ S ↔ f u ≤ f v := fun v => by simp [S]
  obtain ⟨v,m,d⟩ := S.exists_min_image (fun w => count (occupied w.2))
    ⟨u,(h u).mpr le_rfl⟩
  have z := (h v).mp m
  exact ⟨v.1,v.2,fun t w => (p (t,w) (mem_univ _)).trans z,
    fun t w e => d (t,w) ((h _).mpr (z.trans e))⟩

lemma no_labels (d : EvenBox N) {β : ℝ} {k : ℤ} {F : Sources N} {a : ℝ → ℝ}
    (ha : Continuous a) (lo : ∀ x, 0 ≤ a x) {s : Pattern N} {l : Labels N}
    (p : MinimalLinks (markScore β k a F) s l) : l = fun _ => none := by
  funext e
  by_contra b
  have r : occupied l e = true := by
    change l e ≠ none at b
    unfold occupied
    cases t : l e with
    | none => exact (b t).elim
    | some _ => rfl
  obtain ⟨c,w⟩ := link_wall d e
  have u := c.link_face β k F ha lo s l
  have v := p.1 (c.copy true false s) (c.duplicate l)
  have t := p.1 (c.copy true false (s ∘ c.reflectMark true)) (c.duplicate (c.flipLabels l))
  have x := p.2 (c.copy true false s) (c.duplicate l) (by linarith only [t,u])
  have y := p.2 (c.copy true false (s ∘ c.reflectMark true)) (c.duplicate (c.flipLabels l))
    (by linarith only [v,u])
  have := c.dup_count r w
  omega

theorem eliminate (d : EvenBox N) (β : ℝ) (k : ℤ) (F : Sources N) {a : ℝ → ℝ}
    (ha : Continuous a) (lo : ∀ x, 0 ≤ a x) (s : Pattern N) (l : Labels N) :
    ∃ t : Pattern N, markScore β k a F s l ≤ score β k true a t := by
  obtain ⟨t,m,p⟩ := optimize (markScore β k a F)
  refine ⟨t,(p.1 s l).trans_eq ?_⟩
  rw [no_labels d ha lo p]
  simp [markScore,score,integralC,amplitude,observed,Sources.useAt]

end SiteCut

#print axioms SiteCut.optimize
#print axioms SiteCut.no_labels
#print axioms SiteCut.eliminate

end FiveBox
end YMCS.Marked.FiniteLevel
