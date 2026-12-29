import CornerNorm

/-!
# Transport any attained value by a common physical displacement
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

def Batch.place (B : Batch I) (X : B.Sites) (w : Mesh 1) (u : Period) : (B.slide u).Sites :=
  fun i j d => X i j d + ⌊u d/w.a⌋

def Batch.Attains (B : Batch I) (φ : Filter α) (G : α → Mesh 1) (l : ℕ) (z : ℂ) :=
  ∃ Y : α → B.Sites, B.Follows φ G Y ∧
    Tendsto (fun i => B.lattice (Y i) (G i) l) φ (𝓝 z)

lemma round_general (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (x : ℝ) :
    Tendsto (fun i => (G i).a * (⌊x/(G i).a⌋:ℝ)) φ (𝓝 x) := by
  have u := (tendsto_const_nhds (x:=x)).sub v
  rw [sub_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le u tendsto_const_nhds
    (fun i => ?_) (fun i => ?_)
  · have y := (div_lt_iff₀ (G i).pos).mp (Int.lt_floor_add_one (x/(G i).a))
    dsimp
    linarith
  rw [mul_comm]
  exact (le_div_iff₀ (G i).pos).mp (Int.floor_le _)

omit [Fintype I] in
lemma Batch.Follows.place (h : B.Follows φ G Y) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Period) : (B.slide u).Follows φ G (fun i => B.place (Y i) (G i) u) := by
  intro i j d
  have e := round_general v (u d)
  refine ((h i j d).add e).congr fun a => ?_
  simp only [Batch.place,Int.cast_add,mul_add]

lemma Batch.place_eq (B : Batch I) (X : B.Sites) (w : Mesh 1) (l : ℕ) (u : Period) :
    (B.slide u).lattice (B.place X w u) w l = B.lattice X w l := by
  unfold lattice measure
  refine sum_congr rfl fun i _ => congrArg (B.coeff i * ·) ?_
  let b : Site w.sides := fun d => (⌊u d/w.a⌋:ℤ)
  have a : (B.slide u).nodes (B.place X w u) w.sides i =
      fun j => B.nodes X w.sides i j + b := by
    funext j d
    simp [nodes,place,b]
  rw [a]
  exact (InfiniteBox.moment_shift w l _ _ b).symm

lemma Batch.Attains.slide (h : B.Attains φ G l z) (g : Growing φ G) (u : Period) :
    (B.slide u).Attains φ G l z := by
  obtain ⟨Y,a,b⟩ := h
  exact ⟨_,a.place g.1 u,b.congr (fun _ => (B.place_eq ..).symm)⟩

lemma axis_nn (d : Axis) (p : 0 ≤ T) (e : Axis) : 0 ≤ axis d T e := by
  unfold axis
  split <;> simp [p]

#print axioms round_general
#print axioms Batch.Follows.place
#print axioms Batch.place_eq
#print axioms Batch.Attains.slide
#print axioms axis_nn

end YMCS.Marked.Corner.Clover
