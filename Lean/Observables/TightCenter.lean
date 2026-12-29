import TightReflect

/-!
# Centering preserves saturation in the lengthened direction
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

lemma constant_norm (b : 0 ≤ β) (k : ℤ) (z : ℂ) :
    normRP (N:=N) β k (fun _ => z) = ‖z‖ := by
  have h := normRP_mul β k z (fun _ : Field N => (1:ℂ))
  simpa [normRP,innerRP,normalized b] using h

lemma reflect_center (e : t = r+1+s) (h : ∀ j, Together (A₀ j) (B₀ j))
    (g : ∀ j, margin r 2 (A₀ j)) (f : Front T) (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    √‖avg w l p B₀ (Board.join T T)‖ ≤ ‖avg w l p A₀ T‖ +
      √(Padding.factor (beta 1 w.a) l a b r s t *
        (‖avg w l p A₀ (Board.join T T)‖ - ‖avg w l p A₀ T‖^2)) := by
  let z := avg w l p A₀ T
  let F := fun U => piece w l p A₀ T U - z
  have c : Continuous F := (show Continuous (piece w l p A₀ T) from (cont w l p A₀ T).comp fill_cont).sub continuous_const
  have v := square_pad (held w) l a b e F c
  have j := early_pack (count a b r r) g f w l p
  have k := early_pack (count a b t t) (fun i => long_margin e (h i) (g i)) f w l p
  have u : Early (count a b t t) (fun _ => z) := ⟨continuous_const,fun _ => rfl⟩
  have bb := norm_sum (held w) l k u
  rw [constant_norm (held w)] at bb
  rw [joined (count a b t t) (fun i => long_margin e (h i) (g i)) f,joined (count a b r r) g f]
  refine bb.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  rw [square_identify _ _ _ _ (fun U => pack w l p B₀ T U-z)
      (fun U => congrArg (· - z) (same_piece e h g f w l p U)),
    square_identify _ _ _ _ (fun U => pack w l p A₀ T U-z)
      (fun U => congrArg (· - z) (j.2 U))] at v
  unfold z avg at v
  rwa [subtract (held w) l j.1] at v

#print axioms constant_norm
#print axioms reflect_center

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
