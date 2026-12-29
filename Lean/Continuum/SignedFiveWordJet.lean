import SignedFiveEnergyExpand
import SignedFiveJetHelpers
/-! Every inverse-coupling derivative costs at most one volume factor. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}

def Census (N : Shape) (k : ℤ) (s : Set ℝ) (d : ℕ) (B : ℝ) :=
  ∀ β ∈ s, ∀ n ≤ d, ∀ F : Field N → ℂ, LocalWord n F → ‖Torus.expectation β k F‖ ≤ B

lemma one_site_energy (x : Site N) : LocalWord 1 (siteEnergy x) := by
  simpa only [mul_one] using (word_empty N).charge x

theorem word_jet (p : ∀ x ∈ s, 0 < x) (u : 0 ≤ B)
    (w : (Fintype.card (Site N) : ℝ) ≤ D)
    (l : Census N k s d B) (a : LocalWord n F) (b : n+h ≤ d) :
    BJet s D h (derivBill B h) (fun x => Torus.expectation x k F) := by
  have w₀ : 0 ≤ D := le_trans (by positivity) w
  induction h generalizing n F with
  | zero => exact fun x e => l x e n b _ a
  | succ h ih =>
    refine ⟨fun x e => (l x e n (by omega) _ a).trans (deriv_base u _),
      fun x => 6*∑ z, localSlope k F z x,fun x e => local_slope a (p x e) _,?_⟩
    let K := derivBill B h
    have y : 0 ≤ K := deriv_pos u h
    have f (z : Site N) : BJet s D h (2^h*K*K+K) (localSlope k F z) :=
      ((ih a (by omega)).mul (ih (one_site_energy z) (by omega)) y y w₀).sub
        (ih (a.charge z) (by omega))
    apply ((jet_sum w₀ univ _ f).scale 6).more w₀
    rw [card_univ,derivBill]
    have e : ‖(6:ℂ)‖ = 6 := by norm_num
    rw [e,add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg u w₀))
    have u₀ : 0 ≤ 2^h*K*K+K := by positivity
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w u₀)
      (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by unfold K; ring)

end YMCS.Marked.Shell.LocalPhase
end
