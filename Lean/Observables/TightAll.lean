import TightJoin

/-!
# All eight reflected copies remain saturated on every larger cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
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

open Free
variable {a b c d : Span}

def All (U : Filter ι) (l : ℕ) (A : ι → Plan m) (a b c : Span) (D : ι → ℝ) :=
  FreeBoardSharp U l A a b c D (fun _ => True)

lemma All.step (u : All U l A a b c D) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) (h : ∀ᶠ i in U, Free.Fits (A i) c ∧ 0 < D i) :
    All U l (spin ∘ A) b d a D := by
  refine FreeBoardSharp.cycle (B:=fun _ => True) ?_ (fun _ _ => trivial)
  intro T z _
  obtain ⟨S,w,g,o⟩ := split_corner z 2
  have x := u S w (fun _ _ => trivial)
  have y := u _ (w.pair g) (fun _ _ => trivial)
  rcases o with e|e
  · rw [e]
    exact x.transport f g v (h.mono fun _ i => i.1) y
  rw [e]
  exact grow_corner g h f v x y

theorem saturated (h : FreeSeed U l A c D) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) : All U l A d d d D := by
  have g := h.ready.mono fun _ i => And.intro i.2.1 i.2.2.1
  have b₀ : All U l A c c c D := h.board
  have b₁ := b₀.step f v g
  have b₂ := b₁.step f v (g.mono fun _ i => ⟨i.1.spin_room,i.2⟩)
  have b₃ := b₂.step f v (g.mono fun _ i => ⟨i.1.spin_room.spin_room,i.2⟩)
  rwa [show spin ∘ spin ∘ spin ∘ A = A by funext i; exact spin_three _] at b₃

theorem octet (h : FreeSeed U l A c D) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) : FreeSharp U l A d d d D univ :=
  saturated h f v _ full_corner (fun _ _ => trivial)

#print axioms All.step
#print axioms saturated
#print axioms octet

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
