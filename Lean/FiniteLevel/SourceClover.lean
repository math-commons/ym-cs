import SourceLeaf
/-!
# An explicit polynomial estimate for the actual centered physical clover moments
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

namespace Cost
variable {P Q : Field N → ℂ} {x y : ℝ}

open Torus
variable {β a : ℝ} {m : ℕ+}

theorem expectation_bound (d : EvenBox N) (β : ℝ) (k : ℤ) (h : Cost P x) :
    ‖expectation β k P‖ ≤ x := by
  have z := h _ _ (probe_density d β k)
  have e := (h _ _ (show Probes (N:=N) (fun _ => 0) 1 from
    ⟨continuous_const,zero_le_one,by intro F; simp⟩)).2.1
  rw [one_mul] at e
  rw [expectation,norm_div]
  by_cases v : Z N β k = 0
  · simpa [v] using e
  rw [div_le_iff₀ (norm_pos_iff.mpr v),mul_comm]
  exact z.read

theorem center_cost (d : EvenBox (Torus.cube m)) (b : 0 ≤ β) (k : ℤ) (p : Torus.Label) :
    ‖center β k m p‖ ≤ 32768*β :=
  expectation_bound d β k (Y_cost _ p b)

theorem Q_cost (d : EvenBox (Torus.cube m)) (b : 0 < β) (t : a*β = 4)
    (k : ℤ) (p : Torus.Label) (v : Site N) :
    Cost (Torus.Q a β k m p v) (1024*β^4) := by
  have z := (Y_cost v p b.le).sub ((scalar N (center β k m p)).mono (center_cost d b.le k p))
  have h := z.mul (scalar N (((a:ℂ)^3)⁻¹))
  unfold Torus.Q
  simp only [div_eq_mul_inv]
  apply h.mono
  have y : a=4/β := (eq_div_iff b.ne').mpr t
  rw [norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,y,abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp; ring)

def fieldProduct (a β : ℝ) (k : ℤ) (m : ℕ+) {n : ℕ}
    (p : Fin n → Torus.Label) (v : Fin n → Site N) (U : Field N) :=
  ∏ i, Torus.Q a β k m (p i) (v i) U

theorem moment_cost (d : EvenBox (Torus.cube m)) (b : 0 < β) (t : a*β = 4)
    (k : ℤ) {n : ℕ} (p : Fin n → Torus.Label) (v : Fin n → Site N) :
    Cost (fieldProduct a β k m p v) ((1024*β^4)^n) := by
  have h := prod (fun i => Torus.Q a β k m (p i) (v i))
    (fun i => Q_cost d b t k (p i) (v i))
  rw [Fintype.card_fin] at h
  exact h

end Cost

end SiteCut

#print axioms SiteCut.Cost.expectation_bound
#print axioms SiteCut.Cost.center_cost
#print axioms SiteCut.Cost.Q_cost
#print axioms SiteCut.Cost.moment_cost

end FiveBox
end YMCS.Marked.FiniteLevel
