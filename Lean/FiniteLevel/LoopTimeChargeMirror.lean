import LoopTimeChargePresentsInsert
/-!
# Reflected pairing of two presented histories
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

def mirror (k : ℕ) (F H : ObservableAt G) (j : I) :=
  expectation (G.beta j) k (fun U => conj (F (fun s => -s) j U) * H id j U)

namespace Presents
variable {A} {x y z : E} {F H K : ObservableAt G}

lemma mirror_add_left (k : ℕ) (j : I)
    (u : Presents A G x F) (v : Presents A G y H) (b : Presents A G z K) :
    mirror k (F+H) K j = mirror k F K j + mirror k H K j := by
  simp only [mirror,Pi.add_apply,map_add,add_mul]
  exact expect_add _ _ ((Complex.continuous_conj.comp (u.cont (fun s => -s) j)).mul (b.cont id j))
    ((Complex.continuous_conj.comp (v.cont (fun s => -s) j)).mul (b.cont id j))

lemma mirror_add_right (k : ℕ) (j : I)
    (u : Presents A G x F) (v : Presents A G y H) (b : Presents A G z K) :
    mirror k F (H+K) j = mirror k F H j + mirror k F K j := by
  simp only [mirror,Pi.add_apply,mul_add]
  exact expect_add _ _ ((Complex.continuous_conj.comp (u.cont (fun s => -s) j)).mul (v.cont id j))
    ((Complex.continuous_conj.comp (u.cont (fun s => -s) j)).mul (b.cont id j))

lemma mirror_scale_left (k : ℕ) (j : I) (c : ℂ) (F H : ObservableAt G) :
    mirror k (c • F) H j = conj c * mirror k F H j := by
  simp only [mirror,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,expect_scale]

lemma mirror_scale_right (k : ℕ) (j : I) (c : ℂ) (F H : ObservableAt G) :
    mirror k F (c • H) j = c * mirror k F H j := by
  simp only [mirror,Pi.smul_apply,smul_eq_mul]
  rw [← expect_scale]
  apply congrArg
  funext U
  ring

end Presents
end Charge

#print axioms Charge.Presents.mirror_add_left
#print axioms Charge.Presents.mirror_add_right
#print axioms Charge.Presents.mirror_scale_left
#print axioms Charge.Presents.mirror_scale_right

end YMCS.Torus.WilsonLoop.Time
