import CornerForm

/-!
# Sampling the same finite list of state words on every periodic lattice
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

open InfiniteBox.Choice (sumAt Converges reflection)
open InfiniteBox.Quantized (rows)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ} {χ : StateWord → ℂ}
variable {Z : α → Fin m → Axis → ℤ}

def recordAt (l : ℕ) (w : Mesh 1) (a : Plan m) (Z : Fin m → Axis → ℤ) :=
  Torus.moment w.a (beta 1 w.a) l w.ref a.labels (N:=w.sides) (fun i d => (Z i d:ℤ))

def sample (l : ℕ) (w : Mesh 1) (x : StateWord) := recordAt l w x.data (InfiniteBox.round x.data w)

def listBatch (R : Fin m → StateWord) (c : Fin m → ℂ) : Batch (Fin m) :=
  ⟨fun j => (R j).count,fun j => (R j).data,c⟩

def Batch.rounded (B : Batch I) (w : Mesh 1) : B.Sites :=
  fun i => InfiniteBox.round (B.plan i) w

omit [Fintype I] in
lemma Batch.follows (B : Batch I) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    B.Follows φ G (fun i => B.rounded (G i)) :=
  fun i j d => round_general v ((B.plan i).pos j d)

lemma list_future (R : Fin m → StateWord) (c : Fin m → ℂ) : (listBatch R c).Future :=
  ⟨fun i => (R i).upper.1,fun i => (R i).upper.2⟩

lemma list_eval (R : Fin m → StateWord) (c : Fin m → ℂ) (w : Mesh 1) (l : ℕ) :
    (listBatch R c).lattice ((listBatch R c).rounded w) w l = sumAt c R (sample l w) := rfl

lemma lift_data (x : StateWord) : liftWord x.data = x := by
  rw [liftWord,dif_pos x.upper]

lemma list_part (R : Fin m → StateWord) (c : Fin m → ℂ)
    (F : CommonTime.Flow E) (ψ : StateWord → E) :
    (listBatch R c).part F ψ = FourStrip.linear c (Quantized.rows F ψ R) := by
  simp only [Batch.part_sum,listBatch,lift_data,FourStrip.linear,Quantized.rows]

lemma sample_unit (l : ℕ) (w : Mesh 1) : sample l w empty = 1 := by
  simp [sample,recordAt,empty,Torus.moment,XJ.Match.normalized (Stencil.beta_pos w).le]

theorem Growing.cluster (g : Growing φ G) (s : Scalar l r) (v : ↑V₀ ≤ φ) :
    ∃ χ, Converges (↑V₀) (fun i => sample l (G i)) χ := by
  have a (x : StateWord) : ∃ z, Tendsto (fun i => sample l (G i) x) (↑V₀) (𝓝 z) := by
    let B := listBatch (fun _ : Fin 1 => x) (fun _ => 1)
    obtain ⟨z,t⟩ := (B.follows g.1).cluster g (list_future ..) s v
    refine ⟨z,?_⟩
    simpa only [B,list_eval,Choice.sumAt,Fin.sum_univ_one,one_mul] using t
  choose χ c using a
  exact ⟨χ,c⟩

#print axioms Batch.follows
#print axioms list_future
#print axioms list_eval
#print axioms lift_data
#print axioms list_part
#print axioms sample_unit
#print axioms Growing.cluster

end YMCS.Marked.Corner.Clover
