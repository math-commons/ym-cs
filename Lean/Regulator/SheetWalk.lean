import GibbsCapped
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}
    {proj : I → J} {d : ℕ} {z : E} {x : I → E}

/- Sum local increments along a finite set, in an arbitrary order. -/
omit [NormedAddCommGroup E] in
lemma walk {f : Finset I → ℝ} {S : Finset I}
    (p : ∀ T ⊆ S, ∀ i ∈ S, i ∉ T → |f (insert i T) - f T| ≤ a i)
    {B : Finset I} (h : B ⊆ S) : |f B - f ∅| ≤ ∑ i ∈ B, a i := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B n ih =>
    rw [sum_insert n]
    have u := insert_subset_iff.mp h
    exact (abs_sub_le _ (f B) _).trans (add_le_add (p B u.2 i u.1 n) (ih u.2))

omit [NormedAddCommGroup E] in
def paint (x : I → E) (z : E) (S : Finset I) := fun i => if i ∈ S then z else x i

omit [NormedAddCommGroup E] in
lemma blank : paint x z ∅ = x := by funext; simp [paint]

omit [NormedAddCommGroup E] in
lemma add_site (i : I) (S : Finset I) :
    paint x z (insert i S) = update (paint x z S) i z := by
  funext j
  by_cases e : j = i
  · subst j; simp [paint]
  simp [paint,e]

lemma painted (hx : x ∈ box I R) (hz : z ∈ closedBall (0:E) R) (S : Finset I) :
    paint x z S ∈ box I R := by
  intro i
  unfold paint
  split
  · exact hz
  · exact hx i

lemma expense (p : ∀ i, 0 ≤ a i) (l : Lip R h a)
    (hx : x ∈ box I R) (hz : z ∈ closedBall (0:E) R) (S : Finset I) :
    |h (paint x z S) - h x| ≤ 2*R*(∑ i ∈ S, a i) := by
  have g : ∀ T ⊆ S, ∀ i ∈ S, i ∉ T →
      |h (paint x z (insert i T)) - h (paint x z T)| ≤ 2*R*a i := by
    intro T _ i _ _
    rw [add_site]
    refine (l _ (painted hx hz T) i z hz).trans ?_
    rw [mul_comm _ (a _)]
    exact mul_le_mul_of_nonneg_left (diam hz (painted hx hz T i)) (p i)
  simpa only [blank,mul_sum] using walk (f := fun B => h (paint x z B))
    (a := fun i => 2*R*a i) g (Finset.Subset.refl S)

end Sheets
end YMCS.Gibbs
end
