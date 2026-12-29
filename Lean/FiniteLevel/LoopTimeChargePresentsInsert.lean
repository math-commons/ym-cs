import LoopTimeChargePresents
/-!
# Continuum insertion of any polynomial in a single Wilson observable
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

namespace Presents
variable {A} {x y : E} {F H : ObservableAt G}

lemma power (u : Presents A G x F) (i n : ℕ) :
    Presents A G ((A.M i ^ n) x)
      (fun r j U => (insertion (G.loops j i) (G.round j (r 0))).fn U ^ n * F r j U) := by
  induction u with
  | atom v =>
    rw [many_power]
    have e : observedAt G (many i v n) = fun r j U =>
        (insertion (G.loops j i) (G.round j (r 0))).fn U ^ n * observedAt G v r j U := by
      funext r j U
      simp only [observedAt,many,retime,List.map_append,List.map_replicate,read_append,read_pow,Function.comp_apply]
    rw [← e]
    exact .atom _
  | add _ _ a b =>
    rw [map_add]
    simpa only [Pi.add_apply,mul_add] using! add a b
  | scale c _ a =>
    rw [map_smul]
    simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm] using! scale c a

lemma polynomial (u : Presents A G x F) (i : ℕ) (P : Polynomial ℂ) :
    Presents A G (operator A i P x)
      (fun r j U => reading (G.loops j i) (G.round j (r 0)) P U * F r j U) := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    rw [operator,map_add,_root_.add_apply]
    simpa only [operator,reading,eval_add,Pi.add_apply,add_mul] using! add a b
  | monomial n c =>
    rw [apply_mono]
    simpa only [reading,eval_monomial,Pi.smul_apply,smul_eq_mul,mul_assoc] using! scale c (u.power i n)

end Presents
end Charge

#print axioms Charge.Presents.power
#print axioms Charge.Presents.polynomial

end YMCS.Torus.WilsonLoop.Time
