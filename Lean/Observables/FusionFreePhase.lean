import FusionFreeBoard

/-!
# Preserving the phase through three arbitrary real extensions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

variable {a b c d : Span}

variable {B E : Vertex → Prop} {z : ℂ}

structure FreePhased (U : Filter ι) (l : ℕ) (A : ι → Plan m) (a b c : Span) (D : ι → ℝ)
    (B : Vertex → Prop) (z : ℂ) : Prop where
  board : FreeBoardSharp U l A a b c D B
  limit : Tendsto (free_value l A a b c D) (U.curry BoxControl.fine) (𝓝 z)

lemma FreePhased.move (h : FreePhased U l A a b c D B z) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) (r : ∀ᶠ s in U, Fits (A s) c)
    (y : B base) (t : B (Board.flip 2 base)) :
    Tendsto (free_value l A a b d D) (U.curry BoxControl.fine) (𝓝 z) := by
  have m := h.board _ Corner.base (by simpa using y)
  have n := h.board _ (Corner.base.pair base_front) (by simpa [Board.join] using And.intro y t)
  unfold FreeSharp at m n
  have price := use_second U (free_price_limit f a b v).abs
  have u := (n.sub (m.pow 2)).mul price
  rw [one_pow,sub_self,zero_mul] at u
  let Q := fun s => free_value l A a b d D s - free_value l A a b c D s
  have q : Tendsto (fun s => ‖Q s‖^2) (U.curry BoxControl.fine) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) (eventually_curry_iff.mpr ?_) u
    filter_upwards [r] with k g
    filter_upwards [g.safe,(g.mono v.le).safe,pad_eq v] with w s p e₀
    exact free_scaled_change e₀ s p l a b (D k)
  have e : Tendsto Q (U.curry BoxControl.fine) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [sqrt_sq (norm_nonneg _)] using q.sqrt
  simpa only [Q,sub_add_cancel,zero_add] using e.add h.limit

theorem FreePhased.step (h : FreePhased U l A a b c D B z) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) (r : ∀ᶠ s in U, Fits (A s) c)
    (e : ∀ v, E (Board.turn v) → v 2 = false ∧ B v ∧ B (Board.flip 2 v))
    (t : E base) : FreePhased U l (spin ∘ A) b d a D E z := by
  have bb := e base t
  refine ⟨h.board.step f v r e,(h.move f v r bb.2.1 bb.2.2).congr ?_⟩
  intro s
  have m := free_rotate_obs l (A s.1) a b d {base} s.2
  rw [image_singleton,show Board.turn base = base by rfl] at m
  exact congrArg ((D s.1 : ℂ)*·) m.symm


theorem FreePhased.triple (h₀ : FreePhased U l A c c c D (fun _ => True) z)
    (f : Replicas.Profile l Z₀) (v : c.size < d.size) (r : ∀ᶠ i in U, Fits (A i) c) :
    Tendsto (free_value l A d d d D) (U.curry BoxControl.fine) (𝓝 z) := by
  have h₁ := h₀.step (E:=fun x => x 1 = false) f v r (fun _ k => ⟨k,trivial,trivial⟩) rfl
  have h₂ := h₁.step (E:=fun x => x 0 = false ∧ x 1 = false) f v
    (r.mono fun _ k => k.spin_room) (fun _ k => ⟨k.2,k.1,k.1⟩) ⟨rfl,rfl⟩
  have h₃ := h₂.step (E:=fun x => ∀ i, x i = false) f v
    (r.mono fun _ k => k.spin_room.spin_room) (fun _ k => ⟨k 1,⟨k 2,k 0⟩,k 2,k 0⟩) (fun _ => rfl)
  rw [show spin ∘ spin ∘ spin ∘ A = A by funext i; exact spin_three _] at h₃
  exact h₃.limit

#print axioms FreePhased.move
#print axioms FreePhased.step
#print axioms FreePhased.triple

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
