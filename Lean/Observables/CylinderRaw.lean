import CylinderClear

/-!
# A single reflected norm controls each time extension
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}

def normSq (w : Mesh 1) (l : ℕ) (P : Plan m) (x : Fin m → Site N) :=
  (innerRP (beta 1 w.a) l (pack w l P.labels x {base}) (pack w l P.labels x {base})).re

lemma entry_pack (w : Mesh 1) (l : ℕ) (P : Plan m) (x : Fin m → Site N) :
    entry w l P x = pack w l P.labels x {base} := by
  funext U
  have y (j) : Board.site (x j) base = x j := by ext; simp [Board.site,base]
  simp only [entry,pack,prod_singleton,y]

lemma norm_identity (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1) (P : Plan m) :
    normSq w l P (lattice (G w).sides (round P) w) = (matrixEntry G l w P P).re := by
  rw [normSq,← entry_pack,matrix_eval]
  simp only [innerRP,entry_star]

variable {J : Fin m → Site (rect a b r r)} {K₁ : Fin m → Site (rect a b t t)}

theorem norm_pad (e : t = r+1+s) (h : ∀ j, Together (J j) (K₁ j))
    (g : ∀ j, margin r 2 (J j)) (w : Mesh 1) (l : ℕ) (P : Plan m) :
    normSq w l P K₁ ≤ Padding.factor (beta 1 w.a) l a b r s t * normSq w l P J := by
  have v := square_pad (held w) l a b e (piece w l P.labels J {base}) ((cont ..).comp fill_cont)
  have j := early_pack (LengthChange.count a b r r) g base_front w l P.labels
  exact (square_identify _ _ _ _ _ (same_piece e h g base_front w l P.labels)).symm.le.trans
    (v.trans_eq (congrArg (_ * ·) (square_identify _ _ _ _ _ j.2)))

theorem time_change {D : Fin m → Site (rect a b r s)}
    (h : ∀ j, LengthChange.Match (J j) (D j)) (g : ∀ j, margin r 2 (J j))
    (w : Mesh 1) (l : ℕ) (P : Plan m) :
    ‖Torus.moment w.a (beta 1 w.a) l w.ref P.labels D -
      Torus.moment w.a (beta 1 w.a) l w.ref P.labels J‖^2 ≤
      normSq w l P J * LengthChange.price (beta 1 w.a) l a b r s := by
  have z := LengthChange.change_bound (held w) l a b r s (piece w l P.labels J {base})
    ((cont ..).comp fill_cont)
  rw [same_base h g,same_base (D:=J) (fun _ => ⟨rfl,rfl,rfl⟩) g,base_eq,base_eq] at z
  have j := early_pack (LengthChange.count a b r r) g base_front w l P.labels
  rw [square_identify _ _ _ _ _ j.2] at z
  exact z

#print axioms entry_pack
#print axioms norm_identity
#print axioms norm_pad
#print axioms time_change

end YMCS.Marked.InfiniteBox.Cylinder
