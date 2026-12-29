import DoublePositive
import DoublePulse
import GibbsDensity
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
  (hp : ∀ i, (p i).1 = a.slot i)

include hp in
def Double.twins : Gibbs.Pairing (a.slot (l := l)) where
  swap := flip p
  onto j := ⟨p.symm (j,false),by rw [← hp,Equiv.apply_symm_apply]⟩
  other := flip_other p
  fiber := other_slot a p hp

open YMCS.Conditioned

include hp in
theorem Double.gibbs (height : Tall m M)
    {b : ℝ} {g : Modes l N → ℝ}
    (t : Gibbs.Density (a.geometry l height) b R g)
    (sym : ∀ x ∈ Gibbs.box (Slice.Free l N) R, g (x ∘ flip p) = g x)
    (r : 1 ≤ R) (hb : 0 ≤ b) :
    let f := Gibbs.folded a.slot g
    Integrable f (Conditioned.product volume R) ∧ 0 < (∫ y, f y ∂Conditioned.product volume R) ∧
    Integrable g (Conditioned.product volume R) ∧ 0 < (∫ x, g x ∂Conditioned.product volume R) ∧
    |log (∫ y, f y ∂Conditioned.product volume R) - log (∫ x, g x ∂Conditioned.product volume R)/2| ≤
      Comparison.multiplicity l * Forest.count M * (288*exp (-(b*m/4))) := by
  have size : (Fintype.card (Slice.Free l N):ℝ) = 2*Fintype.card (Slice.Free l M) := by
    rw [Fintype.card_congr p,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  have j := t.bound (fun _ => dist_self _) (a.twins p hp) sym size
    volume triple_dim r hb (Nat.cast_nonneg _)
  rw [Comparison.count] at j
  exact j

def singlePatch {x y z B : ℝ} (p : |x-y| ≤ B) : PatchComparison (x-z) (y-z) B where
  n := 1
  low _ := x-z
  high _ := y-z
  patch _ := (x+y)/2-z
  cost _ := B/2
  base := by simp
  cover := by simp
  restrictBase _ := by
    obtain ⟨a,b⟩ := abs_le.mp p
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  restrictCover _ := by
    obtain ⟨a,b⟩ := abs_le.mp p
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  total := by simp; linarith

end Repeated

end
end YMCS.Torus.Vacuum.Forest
