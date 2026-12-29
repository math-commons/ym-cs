import CornerCompact

/-!
# Positivity of the reflected form under varying lattice placements
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

open InfiniteBox.Space InfiniteBox.Multiples
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {u v : Period} {T : ℝ}
variable {z : ℂ}
variable {V₀ : Ultrafilter α} {φ₀ : Filter α}
open scoped ComplexOrder

lemma Batch.Follows.first (h : B.Follows φ G Y) (g : Growing φ G) (p : B.Positive) (l : ℕ) :
    ∀ᶠ i in φ, 0 ≤ (B.duo 2).lattice (B.duoSites (Y i) 2) (G i) l := by
  obtain ⟨H,b,a⟩ := (p.inside.and (eventually_gt_atTop 0)).exists
  filter_upwards [h.room g.1 a b,fits_late g.2 g.1 a 1] with i t v
  have m := v 2
  rw [scale_eq,pow_one,← Five.Exterior.Counts.length_eq,lengthOf,number] at m
  have z := arbitrary_time (Stencil.beta_pos (G i)).le l (N:=(G i).sides)
    (by omega : 2*(Discrete.initial G H i+1) < _) (t.local_test (G i) l 2) (B.test_cont ..)
  rwa [t.on_field,Batch.twice_read,Batch.read_eq] at z

lemma Batch.duo_place (B : Batch I) (X : B.Sites) (w : Mesh 1) (l : ℕ) (v : u 2 = 0) :
    ((B.slide u).duo 2).lattice ((B.slide u).duoSites (B.place X w u) 2) w l =
      (B.duo 2).lattice (B.duoSites X 2) w l := by
  rw [← (B.duo 2).place_eq (B.duoSites X 2) w l u]
  have b : (B.slide u).duoSites (B.place X w u) 2 =
      (B.duo 2).place (B.duoSites X 2) w u := by
    funext i j d
    change Fin (B.width i.1+B.width i.2) at j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [duoSites,place,slide]
    by_cases e : d=2 <;> simp [duoSites,place,slide,reverseTick,e,v]
  rw [b]
  rfl

theorem Batch.Follows.positive (h : B.Follows φ G Y) (g : Growing φ G) (p : B.Future) (l : ℕ) :
    ∀ᶠ i in φ, 0 ≤ (B.duo 2).lattice (B.duoSites (Y i) 2) (G i) l := by
  obtain ⟨u,b,a⟩ := p.locate
  filter_upwards [(h.place g.1 u).first g a l] with i t
  rwa [B.duo_place _ _ _ b] at t

#print axioms Batch.Follows.first
#print axioms Batch.duo_place
#print axioms Batch.Follows.positive

end YMCS.Marked.Corner.Clover
