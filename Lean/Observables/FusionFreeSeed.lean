import FusionFreeRead

/-!
# Transport to all larger scheduled cubes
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

structure FreeSeed (U : Filter ι) (l : ℕ) (A : ι → Plan m) (c : Span) (D : ι → ℝ) : Prop where
  ready : ∀ᶠ i in U, Valid (A i) ∧ Fits (A i) c ∧ 0 < D i ∧ FreeFull l (A i) c c c (D i)⁻¹
  limit : FreeSharp U l A c c c D {base}

lemma FreeSeed.rooms (h : FreeSeed U l A c D) : ∀ᶠ i in U, Fits (A i) c :=
  h.ready.mono fun _ v => v.2.1

lemma FreeSeed.spin_seed (h : FreeSeed U l A c D) : FreeSeed U l (spin ∘ A) c D := by
  refine ⟨h.ready.mono fun _ v =>
    ⟨v.1.spin_valid,v.2.1.spin_room,v.2.2.1,v.2.2.2.cycle⟩,?_⟩
  have t := h.limit.cycle
  rwa [image_singleton,show Board.turn base = base by rfl] at t

lemma FreeSeed.upper (h : FreeSeed U l A c D) (T : Finset Vertex) :
    ∀ᶠ s in U.curry BoxControl.fine, free_reflected l A c c c D T s ≤ 1 := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h.ready] with i v
  obtain ⟨_,q,p,f⟩ := v
  filter_upwards [f.read q q q (inv_pos.mpr p).le T] with w e
  exact (mul_le_mul_of_nonneg_left e (pow_nonneg p.le T.card)).trans_eq
    (by rw [← mul_pow,mul_inv_cancel₀ p.ne',one_pow])

theorem FreeSeed.board (h : FreeSeed U l A c D) : FreeBoardSharp U l A c c c D (fun _ => True) := by
  intro T e _
  induction e generalizing A with
  | base => exact h.limit
  | spin _ ih =>
    have t := (ih h.spin_seed.spin_seed (fun _ _ => trivial)).cycle
    rwa [show spin ∘ spin ∘ spin ∘ A = A by funext i; exact spin_three _] at t
  | pair _ v ih => exact (ih h (fun _ _ => trivial)).square h.rooms v (h.upper _)


theorem FreeSeed.scheduled (h : FreeSeed U l A c D) (f : Replicas.Profile l Z₀)
    (v : c.size < length n)
    {z : ℂ} (u : Tendsto (fun i => (D i:ℂ)*physical l (A i) (cube c)) U (𝓝 z)) :
    Tendsto (fun i => (D i:ℂ)*view l (A i) n n n) U (𝓝 z) := by
  have o : 0 < n := by
    by_contra! k
    rw [show n = 0 by omega, BoxControl.length] at v
    norm_num at v
    exact (not_lt_of_ge c.pos.le) v
  have y := h.ready.mono fun _ k => And.intro k.1 k.2.1
  have a : FreePhased U l A c c c D (fun _ => True) z :=
    ⟨h.board,(free_value_view y _ _ _).mpr u⟩
  have t := a.triple (d:=regular o) f v h.rooms
  exact (value_view (y.mono fun _ k => ⟨k.1,k.2.scheduled o v.le⟩) _ _ _).mp t

#print axioms FreeSeed.rooms
#print axioms FreeSeed.spin_seed
#print axioms FreeSeed.upper
#print axioms FreeSeed.board
#print axioms FreeSeed.scheduled

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
