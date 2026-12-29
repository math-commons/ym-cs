import BoxWord

/-!
# Extension in the third direction for arbitrary finite clover words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {A : Fin m → Site (rect a b r r)} {B : Fin m → Site (rect a b t t)}

def piece (w : Mesh 1) (l : ℕ) (p : Fin m → Label)
    (A : Fin m → Site (rect a b r r)) (T : Finset Vertex) (U : Port a b r) :=
  pack w l p A T (LinkRP.fill U)

lemma same_piece (e : t = r+1+s) (h : ∀ j, Together (A j) (B j))
    (g : ∀ j, margin r 2 (A j)) (f : Front T)
    (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (U : Field (rect a b t t)) :
    (piece w l p A T ∘ Strip.left e)
      (early (N:=rect a b t t) (LengthChange.count a b t t) U) =
      pack w l p B T U := by
  refine prod_congr rfl fun v q => prod_congr rfl fun j _ => ?_
  have z := matched e (together_site (h j) (f v q)) (front_margin (g j) (f v q)) U
    (beta 1 w.a) (p j)
  exact congrArg (fun y => (y - center (beta 1 w.a) l w.ref (p j))/(w.a:ℂ)^3) z

theorem cap_pad (e : t = r+1+s) (h : ∀ j, Together (A j) (B j))
    (g : ∀ j, margin r 2 (A j)) (q : 0 ≤ H) (u : Cap w l p A H) :
    Cap w l p B (Padding.factor (beta 1 w.a) l a b r s t * H) := by
  have y := factor_pos (held w) l a b r s t
  refine cap_of_front (LengthChange.count a b t t) (fun j => long_margin e (h j) (g j))
    (mul_nonneg y.le q) fun T f => ?_
  have v := square_pad (held w) l a b e (piece w l p A T) ((cont ..).comp fill_cont)
  have j := early_pack (LengthChange.count a b r r) g f w l p
  refine (square_identify _ _ _ _ _ (same_piece e h g f w l p)).symm.le.trans (v.trans ?_)
  apply mul_le_mul_of_nonneg_left _ y.le
  exact (square_identify _ _ _ _ _ j.2).le.trans ((Complex.re_le_norm _).trans
    ((pair_norm w l p A f f).le.trans (u _)))

def base : Vertex := fun _ => false

lemma base_front : Front {base} := by simp [Front,base]

lemma base_eq (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (x : Fin m → Site N) :
    avg w l p x {base} = moment w.a (beta 1 w.a) l w.ref p x := by
  have h (j) : Board.site (x j) base = x j := by ext; simp [Board.site,base]
  unfold avg pack Torus.moment
  simp only [prod_singleton,h]


lemma same_base {D : Fin m → Site (rect a b r s)}
    (h : ∀ j, LengthChange.Match (A j) (D j)) (g : ∀ j, margin r 2 (A j))
    (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    LengthChange.avg (LengthChange.count a b r s) (beta 1 w.a) l (piece w l p A {base}) =
      avg w l p D {base} := by
  rw [base_eq,LengthChange.avg,Torus.moment]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  have j (i) : Board.site (A i) base = A i := by ext; simp [Board.site,base]
  unfold piece pack
  rw [prod_singleton]
  refine prod_congr rfl fun i _ => ?_
  rw [j]
  exact congrArg (fun y => (y - center (beta 1 w.a) l w.ref (p i))/(w.a:ℂ)^3)
    (LengthChange.same_clover (β:=beta 1 w.a) (h i) (g i) U (p i))

theorem difference {D : Fin m → Site (rect a b r s)}
    (h : ∀ j, LengthChange.Match (A j) (D j)) (g : ∀ j, margin r 2 (A j))
    (u : Cap w l p A H) :
    ‖avg w l p D {base} - avg w l p A {base}‖^2 ≤
      H * |LengthChange.price (beta 1 w.a) l a b r s| := by
  have z := LengthChange.change_bound (held w) l a b r s (piece w l p A {base})
    ((cont ..).comp fill_cont)
  rw [same_base h g,same_base (D:=A) (fun _ => ⟨rfl,rfl,rfl⟩) g] at z
  have j := early_pack (LengthChange.count a b r r) g base_front w l p
  refine z.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have q := square_identify (beta 1 w.a) l (LengthChange.count a b r r)
    (piece w l p A {base}) (pack w l p A {base}) j.2
  exact (congrArg abs q).le.trans ((Complex.abs_re_le_norm _).trans
    ((pair_norm _ _ _ _ base_front base_front).le.trans (u _)))

#print axioms same_piece
#print axioms cap_pad
#print axioms base_front
#print axioms base_eq
#print axioms same_base
#print axioms difference

end YMCS.Marked.InfiniteBox
