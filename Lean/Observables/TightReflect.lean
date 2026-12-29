import TightNumber

/-!
# A doubled reflected reading controlled by the three unmarked traces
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
variable {a b c d : ℕ} {X Y : ℝ}


variable {A₀ : Fin m → Site (rect a b r r)} {B₀ : Fin m → Site (rect a b t t)}

def mirror := Board.join {base} {base}

lemma mirror_size : mirror.card = 2 := by rw [mirror,twice_card base_front,card_singleton]

lemma joined (e : Cut N r) (g : ∀ j, margin r 2 (x j)) (f : Front T) (w : Mesh 1)
    (l : ℕ) (p : Fin m → Label) :
    ‖avg w l p x (Board.join T T)‖ =
      (innerRP (beta 1 w.a) l (pack w l p x T) (pack w l p x T)).re := by
  have h := early_pack e g f w l p
  rw [← pair_norm w l p x f f]
  exact le_antisymm ((rp_schwarz (held w) l h h).trans_eq (by rw [← sq,h.square (held w) l]))
    (Complex.re_le_norm _)

lemma reflect_double (e : t = r+1+r) (h : ∀ j, Together (A₀ j) (B₀ j))
    (g : ∀ j, margin r 2 (A₀ j)) (f : Front T) (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    ‖avg w l p B₀ (Board.join T T)‖ ≤
      (1+2*√(Padding.factor (beta 1 w.a) l a b r r t * |LengthChange.price (beta 1 w.a) l a b r t|)) *
        ‖avg w l p A₀ (Board.join T T)‖ := by
  have v := Tight.doubled (held w) l a b e (piece w l p A₀ T) ((cont ..).comp fill_cont)
  have j := early_pack (count a b r r) g f w l p
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (toll_correction (held w) a b l r t) (norm_nonneg _))
  rw [joined (count a b t t) (fun j => long_margin e (h j) (g j)) f,joined (count a b r r) g f]
  exact (square_identify _ _ _ _ _ (same_piece e h g f w l p)).symm.le.trans
    (v.trans_eq (congrArg (_ * ·) (square_identify _ _ _ _ _ j.2)))

#print axioms mirror_size
#print axioms joined
#print axioms reflect_double

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
