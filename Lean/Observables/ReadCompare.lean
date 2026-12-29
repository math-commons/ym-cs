import ReadGrow

/-!
# A scale-sensitive comparison between two time lengths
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

variable {A : Fin m → Site (rect a b r r)}

lemma pair_difference {D : Fin m → Site (rect a b r s)}
    (h : ∀ j, LengthChange.Match (A j) (D j)) (g : ∀ j, margin r 2 (A j))
    (u : ‖avg w l p A (Board.join {base} {base})‖ ≤ H) :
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
    ((pair_norm _ _ _ _ base_front base_front).le.trans u))

lemma pair_change (u : ‖observation l P a b c (Board.join {base} {base}) w‖ ≤ H)
    (h : 0 < c) (v : c ≤ d) (g : Safe P c w) (f : Safe P d w) :
    ‖observation l P a b d {base} w - observation l P a b c {base} w‖^2 ≤
      H * |BoxControl.quoted l a b c d w| := by
  have e (j) := f.top a b j
  unfold observation dim3
  unfold dim3 at e
  rw [← BoxControl.half_eq w h v] at e ⊢
  refine pair_difference (a:=full w a) (b:=full w b) (r:=cut w c) (s:=cut w (2*d-c))
    (fun j => ⟨?_,?_,?_⟩) (g.margin a b) u
  · rfl
  · rfl
  exact (g.top a b j).trans (e j).symm

theorem Full.comparison (f : Replicas.Profile l Z₀) (h : Valid P)
    (A : Room P a) (B : Room P b) (D : Room P c) (v : c ≤ d)
    (z : 0 ≤ H) (p : Full l P a b c H) :
    dist (view l P a b d) (view l P a b c)^2 ≤ H^2 * |priceAt Z₀ a b c d| := by
  haveI := BoxControl.fine_live
  have u := D.mono v
  have x := view_limit l (inside h A B u) A.1 B.1 u.1
  have y := view_limit l (inside h A B D) A.1 B.1 D.1
  rw [dist_eq_norm]
  refine le_of_tendsto_of_tendsto ((x.sub y).norm.pow 2)
    ((BoxControl.price_limit f A.1 B.1 D.1 v).abs.const_mul (H^2)) ?_
  have m := p.read A B D z (Board.join {base} {base})
  rw [show (Board.join {base} {base}).card = 2 by
    rw [Board.join,card_union_of_disjoint (Board.disjoint base_front base_front),
      card_image_of_injective _ (flip_inj 2),card_singleton]] at m
  filter_upwards [m,D.safe,u.safe] with w q g j
  exact pair_change q D.1 v g j

#print axioms pair_difference
#print axioms pair_change
#print axioms Full.comparison

end YMCS.Marked.InfiniteBox.FiniteRead
