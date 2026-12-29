import ReadChess

/-!
# Propagation of the full reflection measurement using a single trace ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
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
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

def halfBoard := frontPart false univ

lemma half_full : Board.join halfBoard halfBoard = univ := by
  ext v
  rw [halfBoard,join_parts,copy_mem]
  simp

lemma square_full (e : Cut N r) (g : ∀ j, margin r 2 (x j)) (w : Mesh 1)
    (l : ℕ) (p : Fin m → Label) :
    ‖avg w l p x univ‖ =
      (innerRP (beta 1 w.a) l (pack w l p x halfBoard) (pack w l p x halfBoard)).re := by
  have f : Front halfBoard := part_front false univ
  have h := early_pack e g f w l p
  have z := pair_norm w l p x f f
  rw [half_full] at z
  rw [← z]
  exact le_antisymm ((rp_schwarz (held w) l h h).trans_eq (by rw [← sq,h.square (held w) l]))
    (Complex.re_le_norm _)

variable {A : Fin m → Site (rect a b r r)} {B : Fin m → Site (rect a b t t)}

lemma full_pad (e : t = r+1+s) (h : ∀ j, Together (A j) (B j))
    (g : ∀ j, margin r 2 (A j)) (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    ‖avg w l p B univ‖ ≤ Padding.factor (beta 1 w.a) l a b r s t * ‖avg w l p A univ‖ := by
  have f : Front halfBoard := part_front false univ
  have v := square_pad (held w) l a b e (piece w l p A halfBoard) ((cont ..).comp fill_cont)
  have j := early_pack (LengthChange.count a b r r) g f w l p
  rw [square_full (LengthChange.count a b t t) (fun j => long_margin e (h j) (g j)),
      square_full (LengthChange.count a b r r) g]
  exact (square_identify _ _ _ _ _ (same_piece e h g f w l p)).symm.le.trans
    (v.trans_eq (congrArg (_ * ·) (square_identify _ _ _ _ _ j.2)))

lemma Full.grow (u : Full l P a b c H) (h : Room P c) (v : c < d)
    (t : ∀ᶠ w in BoxControl.fine, toll l a b c d w ≤ J^8) :
    Full l P a b d (J * H) := by
  filter_upwards [u,h.safe,(h.mono v.le).safe,t] with w y g f z
  have e (j) : Together (a:=full w a) (b:=full w b) (r:=cut w c) (t:=cut w d)
      (nodes (dim3 w a b c) w P j) (nodes (dim3 w a b d) w P j) :=
    ⟨rfl,rfl,(g.top a b j).trans (f.top a b j).symm⟩
  rw [mul_pow]
  exact (full_pad (cut_sum w h.1 v) e (g.margin a b) w l P.labels).trans
    (mul_le_mul z y (norm_nonneg _) (by positivity))

#print axioms half_full
#print axioms square_full
#print axioms full_pad
#print axioms Full.grow

end YMCS.Marked.InfiniteBox.FiniteRead
