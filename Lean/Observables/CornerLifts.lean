import CornerSample

/-!
# The limit ignores the choice of integer lift, rounding and common translation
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

def Tracks (φ : Filter α) (G : α → Mesh 1) (a : Plan m) (Z : α → Fin m → Axis → ℤ) :=
  ∀ j d, Tendsto (fun u => (G u).a * (Z u j d:ℝ)) φ (𝓝 (a.pos j d))

def tickShift (w : Mesh 1) (Z : Fin m → Axis → ℤ) (u : Period) :=
  fun j d => Z j d + ⌊u d/w.a⌋

lemma Tracks.refine (h : Tracks φ G a Z) (q : φ₀ ≤ φ) : Tracks φ₀ G a Z :=
  fun j d => (h j d).mono_left q

lemma Tracks.shift (h : Tracks φ G a Z) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (u : Period) :
    Tracks φ G (InfiniteBox.shift a u) (fun i => tickShift (G i) (Z i) u) := by
  intro j d
  refine ((h j d).add (round_general v (u d))).congr fun i => ?_
  simp only [tickShift,Int.cast_add,mul_add]

lemma record_shift (l : ℕ) (w : Mesh 1) (a : Plan m) (Z : Fin m → Axis → ℤ) (u : Period) :
    recordAt l w (InfiniteBox.shift a u) (tickShift w Z u) = recordAt l w a Z := by
  let b : Site w.sides := fun d => (⌊u d/w.a⌋:ℤ)
  simp only [recordAt,tickShift,Int.cast_add,InfiniteBox.shift]
  exact (InfiniteBox.moment_shift w l _ _ b).symm

lemma Tracks.difference (s : Scalar l r) (t : Theory l F ψ) (e : Represents F ψ R₀)
    (h : Tracks φ G a Z) (g : Growing φ G) (p : Upper a) :
    Tendsto (fun i => recordAt l (G i) a (Z i) -
      recordAt l (G i) a (InfiniteBox.round a (G i))) φ (𝓝 0) := by
  let B : Batch Bool := ⟨fun _ => m,fun _ => a,fun b => if b then 1 else -1⟩
  let Y : α → B.Sites := fun i b => if b then Z i else InfiniteBox.round a (G i)
  have f : B.Follows φ G Y := by
    intro i j d
    cases i
    · exact round_general g.1 (a.pos j d)
    exact h j d
  have c : B.Future := ⟨fun _ => p.1, fun _ => p.2⟩
  have y : B.part F ψ = 0 := by simp [Batch.part_sum,B]
  refine (f.zero s t e g c y).congr fun i => ?_
  simp [Batch.lattice,Batch.measure,B,sub_eq_add_neg]
  rfl

theorem Tracks.transport (s : Scalar l r) (t : Theory l F ψ) (e : Represents F ψ R₀)
    (h : Tracks φ G a Z) (g : Growing φ G) (p : Upper (InfiniteBox.shift a u))
    (v : Converges φ (fun i => sample l (G i)) χ) :
    Tendsto (fun i => recordAt l (G i) a (Z i)) φ (𝓝 (χ ⟨m,InfiniteBox.shift a u,p⟩)) := by
  have y := ((h.shift g.1 u).difference s t e g p).add (v ⟨m,InfiniteBox.shift a u,p⟩)
  rw [zero_add] at y
  refine y.congr fun i => ?_
  simp only [sample,sub_add_cancel,record_shift]

#print axioms Tracks.refine
#print axioms Tracks.shift
#print axioms record_shift
#print axioms Tracks.difference
#print axioms Tracks.transport

end YMCS.Marked.Corner.Clover
