import CornerPositive

/-!
# Compactness and vanishing along every refining filter, even for moving insertions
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

lemma Growing.refine (g : Growing φ G) (v : φ₀ ≤ φ) : Growing φ₀ G :=
  ⟨g.1.mono_left v,fun i => (g.2 i).mono_left v⟩

omit [Fintype I] in
lemma Batch.Follows.refine (h : B.Follows φ G Y) (v : φ₀ ≤ φ) :
    B.Follows φ₀ G Y := fun i j d => (h i j d).mono_left v

lemma Batch.Follows.bound_ball (h : B.Follows φ G Y) (g : Growing φ G) (p : B.Future)
    (s : Scalar l r) :
    ∃ C : ℝ, ∀ᶠ i in φ, B.lattice (Y i) (G i) l ∈ Metric.closedBall 0 C := by
  obtain ⟨u,_,a⟩ := p.locate
  let C := ‖(B.slide u).eight.limit l‖ * scaleCost r
  refine ⟨max 1 (C+1),?_⟩
  filter_upwards [(h.place g.1 u).eventually_lt g a s (lt_add_one C)] with i k
  rw [place_eq] at k
  rw [Metric.mem_closedBall,dist_zero_right]
  rcases le_total ‖B.lattice (Y i) (G i) l‖ 1 with b|b
  · exact le_max_of_le_left b
  exact le_max_of_le_right ((le_self_pow₀ b (by decide : 8 ≠ 0)).trans k.le)

lemma Batch.Follows.cluster (h : B.Follows φ G Y) (g : Growing φ G) (p : B.Future)
    (s : Scalar l r) (v : ↑V₀ ≤ φ) :
    ∃ z, Tendsto (fun i => B.lattice (Y i) (G i) l) (↑V₀) (𝓝 z) := by
  obtain ⟨C,a⟩ := h.bound_ball g p s
  let f := fun i => B.lattice (Y i) (G i) l
  obtain ⟨u,_,t⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds (V₀.map f)
    (le_principal_iff.mpr (a.filter_mono v))
  exact ⟨u,t⟩

theorem Batch.Follows.zero (s : Scalar l r) (t : Theory l F ψ) (e : Represents F ψ R₀)
    (h : B.Follows φ G Y) (g : Growing φ G) (p : B.Future) (a : B.part F ψ = 0) :
    Tendsto (fun i => B.lattice (Y i) (G i) l) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨z,q⟩ := h.cluster g p s v
  have b : B.Attains (↑V) G l z := ⟨_,h.refine v,q⟩
  rwa [b.null s t e (g.refine v) p a] at q

#print axioms Growing.refine
#print axioms Batch.Follows.refine
#print axioms Batch.Follows.bound_ball
#print axioms Batch.Follows.cluster
#print axioms Batch.Follows.zero

end YMCS.Marked.Corner.Clover
