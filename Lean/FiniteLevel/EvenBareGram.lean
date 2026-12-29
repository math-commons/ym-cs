import LevelResults
import MirrorPartition
/-!
# The actual paired Wilson determinant on the two halves of an even cut
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}


def pairFactor (k : ℤ) (U : Field N) : ℂ := determinant k U * determinant (-k) U

theorem pair_conj (k : ℤ) (U : Field N) :
    pairFactor k U = determinant k U * conj (determinant k U) := by
  have h := reversal 0 k U
  simpa [density,Torus.gauge,Complex.star_def,pairFactor] using congrArg (determinant k U * ·) h

theorem pairFactor_norm (k : ℤ) (U : Field N) :
    pairFactor k U = ((‖determinant k U‖^2:ℝ):ℂ) := by
  rw [pair_conj,Complex.mul_conj',Complex.ofReal_pow]

theorem pairFactor_cont (k : ℤ) : Continuous (pairFactor (N:=N) k) :=
  (determinant_continuous k).mul (determinant_continuous (-k))

theorem Cut.pair_expand (c : Cut N) (B : Field N) (k : ℤ) :
    Expansion (fun V U => pairFactor k (c.paste B U V)) :=
  (c.expansion B k).mul (c.expansion B (-k))

namespace Cut
variable (c : Cut N)
def pairedPanel (B : Field N) (k : ℤ) (f g : Field N → ℝ) :=
  ∫ U, ∫ V, pairFactor k (c.paste B U V) * ((f U:ℂ) * (g V:ℂ)) ∂prior N ∂prior N

theorem pairedArithmetic (B : Field N) (k : ℤ) {f g : Field N → ℝ}
    (h : Continuous f) (v : Continuous g) :
    2 * ‖c.pairedPanel B k f g‖ ≤ (c.pairedPanel B k f f).re + (c.pairedPanel B k g g).re ∧
    0 ≤ (c.pairedPanel B k f f).re ∧ 0 ≤ (c.pairedPanel B k g g).re := by
  obtain ⟨J,u,p,q,t⟩ := c.pair_expand B k
  let a := fun (l : Field N → ℝ) i => feature (prior N) (p i) l
  have e {l m : Field N → ℝ} (x : Continuous l) (y : Continuous m) :
      c.pairedPanel B k l m = dot (a l) (a m) := by
    unfold pairedPanel
    simp only at t
    simp_rw [t]
    exact average_features _ _ q x y
  rw [e h v,e h h,e v v]
  exact ⟨dot_bound _ _,dot_positive _,dot_positive _⟩
end Cut

#print axioms pair_conj
#print axioms pairFactor_norm
#print axioms pairFactor_cont
#print axioms Cut.pair_expand
#print axioms Cut.pairedArithmetic

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
