import FusionVariance

/-!
# A sharp length comparison for any set of transverse reflected copies
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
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

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {X : Fin m → Site (rect a b r r)} {Y : Fin m → Site (rect a b r s)}

lemma same_front (h : ∀ j, LengthChange.Match (X j) (Y j)) (g : ∀ j, margin r 2 (X j))
    (f : Front T) (w : Mesh 1) (l : ℕ) (p : Fin m → Label) (z : ℂ) :
    LengthChange.avg (LengthChange.count a b r s) (beta 1 w.a) l
      (fun U => piece w l p X T U - z) = avg w l p Y T - z := by
  unfold avg LengthChange.avg
  rw [← mean_sub (held w) _ (cont w l p Y T) z]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_)
  unfold piece pack
  refine congrArg (· - z) (prod_congr rfl fun v u => prod_congr rfl fun j _ => ?_)
  have m : LengthChange.Match (Board.site (X j) v) (Board.site (Y j) v) := by
    obtain ⟨c,d,e⟩ := h j
    unfold LengthChange.Match
    simp only [Board.site,c,d,f v u,Bool.false_eq_true,↓reduceIte,e]
    exact ⟨rfl,rfl,True.intro⟩
  exact congrArg (fun y => (y - center (beta 1 w.a) l w.ref (p j))/(w.a:ℂ)^3)
    (LengthChange.same_clover (β:=beta 1 w.a) m (front_margin (g j) (f v u)) U (p j))

theorem change_variance (h : ∀ j, LengthChange.Match (X j) (Y j))
    (g : ∀ j, margin r 2 (X j)) (f : Front T) (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    ‖avg w l p Y T - avg w l p X T‖^2 ≤
      (‖avg w l p X (Board.join T T)‖ - ‖avg w l p X T‖^2) *
        |LengthChange.price (beta 1 w.a) l a b r s| := by
  let z := avg w l p X T
  have m := LengthChange.change_bound (held w) l a b r s (fun U => piece w l p X T U-z)
    (show Continuous (fun U => piece w l p X T U - z) from
      (show Continuous (piece w l p X T) from (cont w l p X T).comp fill_cont).sub continuous_const)
  erw [same_front h g f w l p z,same_front (Y:=X) (fun _ => ⟨rfl,rfl,rfl⟩) g f w l p z,sub_sub_sub_cancel_right] at m
  have i := early_pack (LengthChange.count a b r r) g f w l p
  have y : Early (LengthChange.count a b r r) (fun U => pack w l p X T U-z) :=
    ⟨i.1.sub continuous_const,fun U => congrArg (· - z) (i.2 U)⟩
  rw [square_identify _ _ _ _ _ y.2] at m
  have t := y.square (held w) l
  rw [← t] at m
  refine m.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    |>.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
  rw [t]
  unfold z avg
  rw [subtract (held w) _ i.1]
  exact sub_le_sub ((Complex.re_le_norm _).trans_eq (pair_norm w l p X f f)) le_rfl

#print axioms same_front
#print axioms change_variance

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
