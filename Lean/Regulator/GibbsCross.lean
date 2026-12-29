import GibbsBundle
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Conditioning Function
variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}

variable {proj : I → J}

variable [Fintype I] [DecidableEq J]

namespace Pairing
variable (s : Pairing proj)

def edit (x : I → E) (i : I) (z : E) := update (update x i z) (s.swap i) z

omit [Fintype I] [DecidableEq J] in
lemma cross (q : Mixed R P H) {x : I → E} (hx : x ∈ box I R)
    (i j : I) (n : proj i ≠ proj j) (e : x (s.swap j) = x j)
    {z w : E} (hz : z ∈ closedBall (0:E) R) (hw : w ∈ closedBall (0:E) R) :
    |(P (update (s.edit x j w) i z)-P (update x i z)) - (P (s.edit x j w)-P x)| ≤
      (H i j+H i (s.swap j))*dist z (x i)*dist w (x j) := by
  have a : i ≠ j := fun t => n (by rw [t])
  have b : i ≠ s.swap j := fun t => n (by rw [t,s.same])
  have u := q _ hx _ _ a _ hz _ hw
  have v := q _ (inside hx j hw) _ _ b _ hz _ hw
  rw [update_of_ne a,update_of_ne (s.other j),e] at v
  unfold edit
  rw [abs_le] at u v ⊢
  constructor <;> linarith only [u.1,u.2,v.1,v.2]

omit [Fintype I] [DecidableEq J] [NormedAddCommGroup E] in
lemma commute (x : I → E) (i j : I) (n : proj i ≠ proj j) (z w : E) :
    s.edit (update x i z) j w = update (s.edit x j w) i z := by
  have a : i ≠ j := fun t => n (by rw [t])
  have b : i ≠ s.swap j := fun t => n (by rw [t,s.same])
  rw [edit,edit,update_comm (β := fun _ => E) a z w x,update_comm (β := fun _ => E) b]

include s in
lemma lower_mixed (q : Mixed R P H) : Mixed R (lower proj P) (foldedH proj H) := by
  intro y hy i j n z hz w hw
  obtain ⟨u,rfl⟩ := s.onto i
  obtain ⟨v,rfl⟩ := s.onto j
  let x := pull proj y
  have hx : x ∈ box I R := pull_in hy proj
  have e : x (s.swap v) = x v := by simp [x,pull,s.same]
  have a := s.cross q hx _ _ n e hz hw
  have b := s.cross q (inside hx u hz) (s.swap u) v (by rwa [s.same])
    (by rw [update_of_ne (show s.swap v ≠ u by
      intro g; apply n; rw [← g,s.same]),update_of_ne (show v ≠ u by
        intro g; apply n; rw [g]),e]) hz hw
  have g : v ≠ u := fun t => n (by rw [t])
  rw [s.commute _ _ _ n,update_of_ne (s.other u),update_of_ne g,
    show x (s.swap u) = x u by simp [x,pull,s.same]] at b
  simp only [lower,s.both,foldedH,s.bundle]
  unfold edit x pull at a b
  unfold pull
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]
end Pairing

end YMCS.Gibbs
end
