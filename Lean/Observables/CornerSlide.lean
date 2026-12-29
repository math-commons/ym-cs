import CornerSummands
import OffsetTwo

/-!
# Center one reflected pair on the stationary space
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

lemma slide_pair (a : Plan m) (b : Plan n) (d : Axis) (t : ℝ) :
    InfiniteBox.shift (pairPlan d (InfiniteBox.shift a (axis d t)) (InfiniteBox.shift b (axis d t)))
      (axis d t) = Space.joined a (mirrorPlan d b) (axis d (2*t)) := by
  unfold InfiniteBox.shift pairPlan Space.joined mirrorPlan
  congr 1
  funext j k
  induction j using Fin.addCases <;>
    by_cases v : k=d <;> simp [negateAxis,axis,InfiniteBox.shift,v]
  ring

lemma upper_back (q : Upper (InfiniteBox.shift a u)) (h : u 2 = 0) : Upper a := by
  refine ⟨fun i j e => q.1 (show (InfiniteBox.shift a u).pos i =
    (InfiniteBox.shift a u).pos j by simp [InfiniteBox.shift,e]),?_⟩
  intro i
  simpa only [InfiniteBox.shift,h,add_zero] using q.2 i

lemma lift_slide (s : Scalar l r) (g : Theory l F ψ) (q : Upper (InfiniteBox.shift a u))
    (v : u 2 = 0) :
    vacuumPart F (ψ (liftWord (InfiniteBox.shift a u))) = vacuumPart F (ψ (liftWord a)) := by
  have p := upper_back q v
  have e : Space.flat u = u := by
    funext j
    by_cases h : j = 2
    · subst j; exact (if_pos rfl).trans v.symm
    simp [Space.flat,h]
  obtain ⟨T,h⟩ := Space.action g.products
  have z := Inertia.Offset.projection s h g u ⟨m,a,p⟩
  rw [liftWord,dif_pos q,liftWord,dif_pos p]
  have y : travel ⟨m,a,p⟩ u = ⟨m,InfiniteBox.shift a u,q⟩ := by
    simp only [travel,e]
  rwa [y] at z

lemma opposite (s : Scalar l r) (g : Theory l F ψ) (e : Represents F ψ R₀)
    (p : Upper a) (q : Upper b) (v : d ≠ 2) :
    Tendsto (fun t : ℝ => vacuumPart F (ψ (liftWord
      (pairPlan d (InfiniteBox.shift a (axis d t)) (InfiniteBox.shift b (axis d t)))))) atTop
      (𝓝 (R₀ (vacuumPart F (ψ (liftWord a))) (vacuumPart F (ψ (liftWord (mirrorPlan d b)))))) := by
  let x : StateWord := ⟨m,a,p⟩
  let y : StateWord := ⟨n,mirrorPlan d b,mirror_upper q v⟩
  have t : Tendsto (fun t : ℝ => 2*t) atTop atTop := tendsto_id.const_mul_atTop two_pos
  rw [show liftWord a = x by rw [liftWord,dif_pos p],show liftWord (mirrorPlan d b) = y by
    rw [liftWord,dif_pos (mirror_upper q v)]]
  refine ((along_product s g e v x y).comp t).congr' ?_
  filter_upwards [t.eventually (apart_at d x y)] with L c
  have w := upper_along v c
  have h := w
  change Upper (Space.joined a (mirrorPlan d b) (axis d (2*L))) at h
  rw [← slide_pair] at h
  rw [← lift_slide s g h (by simp [axis,v.symm]),slide_pair,Function.comp_apply,
    Multiples.along,dif_pos w,liftWord,dif_pos w]

#print axioms slide_pair
#print axioms upper_back
#print axioms lift_slide
#print axioms opposite

end YMCS.Marked.Corner.Clover
