import FusionFrame

/-!
# A real length increase and its two complementary cuts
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

def FreeFull (l : ℕ) (P : Plan m) (a b c : Span) (H : ℝ) :=
  ∀ᶠ w in BoxControl.fine, ‖free_observation l P a b c univ w‖ ≤ H^8

lemma FreeFull.cycle (h : FreeFull l P a b c H) : FreeFull l (spin P) b c a H := by
  have z : univ.image Board.turn = univ :=
    image_univ_of_surjective (Finite.injective_iff_surjective.mp turn_inj)
  filter_upwards [h] with w u
  rw [← z,free_rotate_obs]
  exact u

theorem FreeFull.read (u : FreeFull l P a b c H) (A : Fits P a) (B : Fits P b) (C : Fits P c)
    (h : 0 ≤ H) (T : Finset Vertex) :
    ∀ᶠ w in BoxControl.fine, ‖free_observation l P a b c T w‖ ≤ H^T.card := by
  filter_upwards [u,eventually_all.mpr fun j => free_cuts j l A B C] with w v y
  have p : free_observation l P a b c ∅ w = 1 := by
    unfold free_observation avg pack
    simp [normalized (held w)]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 8 ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact (chess (f:=fun T => free_observation l P a b c T w) p y T).trans
    (pow_le_pow_left₀ (norm_nonneg _) v _)


def pad (c d : Span) (w : Mesh 1) := d.edge w - (c.edge w + 1)

def far (c d : Span) (w : Mesh 1) := d.edge w + 1 + pad c d w

lemma pad_eq (v : c.size < d.size) :
    ∀ᶠ w in BoxControl.fine, d.edge w = c.edge w + 1 + pad c d w := by
  filter_upwards [Tendsto.eventually_lt c.reaches d.reaches v] with w e
  have y : slots c.edge w < slots d.edge w :=
    by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp e
  unfold slots LengthChange.side at y
  unfold pad; omega

lemma pad_limit (v : c.size < d.size) :
    Stress.tracks Mesh.a BoxControl.fine (slots (pad c d)) (d.size-c.size) := by
  unfold Stress.tracks
  have y := d.reaches
  have z := c.reaches
  unfold Stress.tracks at y z
  apply (y.sub z).congr'
  filter_upwards [pad_eq v] with w h
  simp only [slots,LengthChange.side,h,Nat.cast_add,Nat.cast_one]
  ring

lemma far_eq (h : d.edge w = c.edge w + 1 + pad c d w) :
    slots d.edge w = LengthChange.side (c.edge w) (far c d w) := by
  unfold slots LengthChange.side far; omega

def free_price (l : ℕ) (a b c d : Span) (w : Mesh 1) :=
  LengthChange.price (beta 1 w.a) l (slots a.edge w) (slots b.edge w) (c.edge w) (far c d w)

lemma free_price_limit (f : Replicas.Profile l Z₀) (a b : Span) (v : c.size < d.size) :
    Tendsto (free_price l a b c d) BoxControl.fine
      (𝓝 (LengthChange.factor Z₀ a.size b.size c.size (d.size+(d.size-c.size)))) :=
  LengthChange.factor_limit (D:=id) (R:=c.edge) (V:=far c d)
    f BoxControl.shrinks a.pos b.pos c.pos (add_pos d.pos (sub_pos.mpr v))
    a.reaches b.reaches c.reaches (joined d.edge (pad c d) d.reaches (pad_limit v))

#print axioms FreeFull.cycle
#print axioms FreeFull.read
#print axioms pad_eq
#print axioms pad_limit
#print axioms far_eq
#print axioms free_price_limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Free
