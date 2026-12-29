import FusionFreeChange

/-!
# Propagation of the reflected bounds between real lengths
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

def free_reflected (l : ℕ) (A : ι → Plan m) (a b c : Span) (D : ι → ℝ) (T : Finset Vertex)
    (s : ι × Mesh 1) := free_reading l (A s.1) a b c (D s.1) T s.2

def FreeSharp (U : Filter ι) (l : ℕ) (A : ι → Plan m) (a b c : Span) (D : ι → ℝ)
    (T : Finset Vertex) :=
  Tendsto (free_reflected l A a b c D T) (U.curry BoxControl.fine) (𝓝 1)

theorem FreeSharp.transport (u : FreeSharp U l A a b c D T) (f : Replicas.Profile l Z₀)
    (t : Front T) (v : c.size < d.size)
    (h : ∀ᶠ i in U, Fits (A i) c) (r : FreeSharp U l A a b c D (Board.join T T)) :
    FreeSharp U l A a b d D T := by
  unfold FreeSharp at *
  have z := use_second U (free_price_limit f a b v).abs
  refine tends_difference u r z (eventually_curry_iff.mpr ?_)
  filter_upwards [h] with i g
  filter_upwards [g.safe,(g.mono v.le).safe,pad_eq v] with w s p e₀
  exact free_relative_change t e₀ s p l a b (D i)

lemma FreeSharp.cycle (h : FreeSharp U l A a b c D T) :
    FreeSharp U l (spin ∘ A) b c a D (T.image Board.turn) := by
  unfold FreeSharp at *
  exact h.congr fun s => by
    simp only [free_reflected,free_reading,Function.comp_apply,free_rotate_obs,
      card_image_of_injective _ turn_inj]

lemma FreeSharp.square (u : FreeSharp U l A a b c D T) (h : ∀ᶠ i in U, Fits (A i) c)
    (t : Front T) (p : ∀ᶠ s in U.curry BoxControl.fine,
      free_reflected l A a b c D (Board.join T T) s ≤ 1) :
    FreeSharp U l A a b c D (Board.join T T) := by
  unfold FreeSharp at *
  have y := u.pow 2
  rw [one_pow] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' y tendsto_const_nhds ?_ p
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h] with i g
  filter_upwards [g.safe] with w s
  exact free_relative_square t s l a b (D i)

def FreeBoardSharp (U : Filter ι) (l : ℕ) (A : ι → Plan m) (a b c : Span) (D : ι → ℝ)
    (g : Vertex → Prop) :=
  ∀ T : Finset Vertex, Corner T → (∀ v ∈ T, g v) → FreeSharp U l A a b c D T

variable {B E : Vertex → Prop}

lemma FreeBoardSharp.cycle (h : FreeBoardSharp U l A a b c D B)
    (e : ∀ v, E (Board.turn v) → B v) : FreeBoardSharp U l (spin ∘ A) b c a D E := by
  intro T j f
  have i := h _ j.spin.spin (fun v u =>
    e v (f _ ((pivot T) ▸ mem_image_of_mem Board.turn u)))
  have r := i.cycle
  rwa [pivot] at r

theorem FreeBoardSharp.step (h : FreeBoardSharp U l A a b c D B) (f : Replicas.Profile l Z₀)
    (v : c.size < d.size) (r : ∀ᶠ z in U, Fits (A z) c)
    (e : ∀ v, E (Board.turn v) → v 2 = false ∧ B v ∧ B (Board.flip 2 v)) :
    FreeBoardSharp U l (spin ∘ A) b d a D E := by
  refine FreeBoardSharp.cycle (B:=fun v => v 2 = false ∧ B v ∧ B (Board.flip 2 v)) ?_ e
  intro T z u
  have t : Front T := fun x g => (u x g).1
  refine (h T z (fun x g => (u x g).2.1)).transport f t v r (h _ (z.pair t) ?_)
  intro x g
  rcases mem_union.mp g with k|k
  · exact (u _ k).2.1
  obtain ⟨y,p,rfl⟩ := mem_image.mp k
  exact (u _ p).2.2

#print axioms FreeSharp.transport
#print axioms FreeSharp.cycle
#print axioms FreeSharp.square
#print axioms FreeBoardSharp.cycle
#print axioms FreeBoardSharp.step

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
