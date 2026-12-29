import CornerMoving

/-!
# Exact fixed-torus limits for mixed signed arrays with arbitrary integer lifts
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

def Batch.finite (B : Batch I) (l : ℕ) (D : Period) :=
  ∑ i, B.coeff i * physical l (B.plan i) D

def Batch.limit (B : Batch I) (l : ℕ) := ∑ i, B.coeff i * plane l (B.plan i)

def Batch.lattice (B : Batch I) (X : B.Sites) (w : Mesh 1) (l : ℕ) :=
  B.measure X w.sides w l

omit [Fintype I] in
lemma Batch.Follows.single (h : B.Follows φ G Y) (l : ℕ) (v : Tendsto G φ (approach thermalNode D))
    (i : I) (a : Clear (B.plan i) D) :
    Tendsto (fun u => Torus.moment (G u).a (beta 1 (G u).a) l (G u).ref
      (B.plan i).labels (B.nodes (Y u) (G u).sides i)) φ (𝓝 (physical l (B.plan i) D)) := by
  have q := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos (B.plan i).labels).2 _
    a).2.comp (h.lift i v a)
  simp only [Function.comp_def,Torus.reading,observe] at q
  exact q

lemma Batch.Follows.torus (h : B.Follows φ G Y) (l : ℕ) (v : Tendsto G φ (approach thermalNode D))
    (a : ∀ i, Clear (B.plan i) D) :
    Tendsto (fun u => B.lattice (Y u) (G u) l) φ (𝓝 (B.finite l D)) := by
  unfold lattice measure finite
  exact tendsto_finsetSum _ fun i _ => (h.single l v i (a i)).const_mul _

lemma Batch.Follows.cube (h : B.Follows φ G Y) (l : ℕ)
    (v : Tendsto (fun u => (G u).a) φ (𝓝 0)) (p : 0 < H)
    (a : ∀ i, Clear (B.plan i) (fun _ => H)) :
    Tendsto (fun u => B.measure (Y u) (refShape (Discrete.initial G H u)) (G u) l) φ
      (𝓝 (B.finite l (fun _ => H))) := by
  let N := fun u => lengthOf (Discrete.initial G H u)
  have b : ∀ u, 2 ≤ N u := by intro; unfold N lengthOf; omega
  have t : Stress.tracks (fun u => (G u).a) φ N H := by
    unfold N
    simp_rw [Five.Exterior.Counts.length_eq]
    exact width_tracks v p
  have e : B.Follows φ (Discrete.block G N b) Y := h
  have z := e.torus l (block_limit b v t) a
  exact z

lemma Batch.cubes (B : Batch I) (s : Scalar l r) (h : ∀ i, Function.Injective (B.plan i).pos) :
    Tendsto (fun n => B.finite l (periods n n n)) atTop (𝓝 (B.limit l)) :=
  tendsto_finsetSum _ fun i _ => (InfiniteBox.cube_limit s (h i)).const_mul _

#print axioms Batch.Follows.single
#print axioms Batch.Follows.torus
#print axioms Batch.Follows.cube
#print axioms Batch.cubes

end YMCS.Marked.Corner.Clover
