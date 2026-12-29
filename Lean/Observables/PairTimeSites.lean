import PairTimeChange

/-!
# Time comparison for any clover word and its mirror
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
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
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

variable {A₀ : Fin m → Site (rect a b r r)} {B₀ : Fin m → Site (rect a b t t)}
variable {C₀ : Fin m → Site (rect a b q q)}

lemma placed (e : t = r+1+r) (g : q = r+1+s) (d : o = s+1+s)
    (j : ∀ i, Together (A₀ i) (B₀ i)) (k : ∀ i, Together (A₀ i) (C₀ i))
    (h : ∀ i, margin r 2 (A₀ i)) (w : Mesh 1) (l : ℕ) (p : Fin m → Label) :
    (‖avg w l p B₀ mirror‖ - ‖avg w l p C₀ mirror‖)^2 ≤
      Padding.factor (beta 1 w.a) l a b r r t *
        LengthChange.price (beta 1 w.a) l a b t o * ‖avg w l p A₀ mirror‖^2 := by
  have z := PairTime.change (held w) l a b e g d (piece w l p A₀ {base})
    ((cont ..).comp fill_cont)
  have y := early_pack (count a b r r) h base_front w l p
  erw [square_identify _ _ _ _ _ (same_piece e j h base_front w l p),
    square_identify _ _ _ _ _ (same_piece g k h base_front w l p),
    square_identify _ _ _ _ _ y.2] at z
  rw [mirror,joined (count a b t t) (fun i => long_margin e (j i) (h i)) base_front,
    joined (count a b q q) (fun i => long_margin g (k i) (h i)) base_front,
    joined (count a b r r) h base_front]
  exact z

lemma double_cut (w : Mesh 1) (i : 0 < n) : cut w (2*n) = cut w n+1+cut w n := by
  have h := cut_sum w i (show n < 2*n by omega)
  rwa [show 2*n-n=n by omega] at h

#print axioms placed
#print axioms double_cut

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
