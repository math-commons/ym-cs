import CornerZero

/-!
# Drop the first-octant convention and keep only positive times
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

def displace (t : ℝ) (d : Axis) := if d=2 then 0 else t

lemma Batch.Future.locate (p : B.Future) :
    ∃ u : Period, u 2 = 0 ∧ (B.slide u).Positive := by
  have w : ∀ᶠ T : ℝ in atTop, ∀ d, (B.slide (displace T)).Above d := by
    change ∀ᶠ T : ℝ in atTop, ∀ d i (j : Fin (B.width i)), 0 < (B.plan i).pos j d + displace T d
    refine eventually_all.mpr fun d => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop (-(B.plan i).pos j d)] with t a
    by_cases v : d=2
    · subst d; simpa [displace] using p.2 i j
    rw [displace,if_neg v]
    linarith only [a]
  obtain ⟨T,e⟩ := w.exists
  exact ⟨displace T,by simp [displace],p.1.slide _,e⟩

lemma Batch.Future.stationary (s : Scalar l r) (t : Theory l F ψ) (h : B.Future) (v : u 2 = 0) :
    (B.slide u).part F ψ = B.part F ψ := by
  rw [part_sum,part_sum]
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (B.coeff i • ·) (lift_slide s t
    (shift_upper (u:=u) (h.upper i) v.ge) v)

theorem Batch.Attains.null [φ.NeBot] (s : Scalar l r) (t : Theory l F ψ)
    (e : Represents F ψ R₀) (h : B.Attains φ G l z) (g : Growing φ G)
    (p : B.Future) (a : B.part F ψ = 0) : z = 0 := by
  obtain ⟨u,v,b⟩ := p.locate
  exact (h.slide g u).zero s t e g b ((p.stationary s t v).trans a)

#print axioms Batch.Future.locate
#print axioms Batch.Future.stationary
#print axioms Batch.Attains.null

end YMCS.Marked.Corner.Clover
