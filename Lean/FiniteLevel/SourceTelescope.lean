import SourceCenter
/-!
# Propagate the centering change through any finite product, with coincident sites allowed
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace MomentCap
open LocalDet Near Vacuum.Forest

variable {I : Type} {x t : ℝ} {f g : I → Field N → ℂ}

lemma telescope (a : 0 ≤ x) (b : 0 ≤ t) (p : ∀ i, Cost (f i) (2*x))
    (q : ∀ i, Cost (g i) x) (d : ∀ i, Cost (fun U => f i U - g i U) (t*x))
    (S : Finset I) :
    Cost (fun U => ∏ i ∈ S, g i U) (x^S.card) ∧
    Cost (fun U => (∏ i ∈ S, f i U) - ∏ i ∈ S, g i U) (t*(3*x)^S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sub_self,card_empty,pow_zero,mul_one]
    exact ⟨by simpa using Cost.scalar N 1,(Cost.scalar N 0).mono (by simpa using b)⟩
  | @insert i S h u =>
    simp only [prod_insert h,card_insert_of_notMem h,pow_succ']
    refine ⟨(q i).mul u.1,?_⟩
    have k := ((p i).mul u.2).add ((d i).mul u.1)
    have e : (fun U => f i U * (∏ j ∈ S, f j U) - g i U * ∏ j ∈ S, g j U) =
        fun U => f i U * ((∏ j ∈ S, f j U) - ∏ j ∈ S, g j U) +
          (f i U - g i U) * ∏ j ∈ S, g j U := by funext U; ring
    rw [e]
    apply k.mono
    have j := pow_le_pow_left₀ a (by linarith only [a] : x ≤ 3*x) S.card
    linarith only [mul_le_mul_of_nonneg_left j (mul_nonneg b a)]

variable {β a : ℝ} {k : ℤ} {h : ℕ+} {m n : ℕ}
def raw (a β : ℝ) (k : ℤ) (h : ℕ+) (m : ℕ) (p : Fin n → Torus.Label)
    (v : Fin n → Site N) (U : Field N) := ∏ i, centered a β k h m (p i) (v i) U

theorem raw_cost (w : Ready (Torus.cube h) β k m n) (b : a*β = 4)
    (p : Fin n → Torus.Label) (v : Fin n → Site N) :
    Cost (raw a β k h m p v) ((2048*β^4)^n) ∧
    Cost (fun U => raw a β k h m p v U - Cost.fieldProduct a β k h p v U)
      (2 * residue (request n β) * (3072*β^4)^n) := by
  have c := fun i => centered_cost w b (p i) (v i)
  have z := Cost.prod _ c
  have y := telescope (by positivity) (mul_nonneg (by norm_num) (residue_nn _)) c
    (fun i => Cost.Q_cost w.even (zero_lt_one.trans w.beta) b k (p i) (v i))
    (fun i => change w b (p i) (v i)) univ
  have y' := y.2
  rw [Fintype.card_fin,show (2:ℝ)*(1024*β^4)=2048*β^4 by ring] at z
  rw [card_univ,Fintype.card_fin,show (3:ℝ)*(1024*β^4)=3072*β^4 by ring] at y'
  exact ⟨z,y'⟩

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.telescope
#print axioms SiteCut.MomentCap.raw_cost

end FiveBox
end YMCS.Marked.FiniteLevel
