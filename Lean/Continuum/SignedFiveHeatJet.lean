import SignedFiveHeatPrice
/-! Energy insertions discount the cost of all parameter derivatives by one power per order. -/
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

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {A Z₀ : ℝ} {X : Samples n}

def HeatCensus (N : Shape) (k : ℤ) (s : Set ℝ) (d : ℕ) (A B : ℝ) :=
  ∀ β ∈ s, ∀ n ≤ d, ∀ F : Field N → ℂ, Heated n F → ‖Torus.expectation β k F‖ ≤ A^n * B

theorem heat_jet (p₀ : ∀ x ∈ s, 0 < x) (u₀ : 0 ≤ A) (u : 0 ≤ B)
    (w : (Fintype.card (Site N) : ℝ)*A ≤ D)
    (l : HeatCensus N k s d A B) (a : Heated n F) (b₀ : n+h ≤ d) :
    BJet s D h (A^n * derivBill B h) (fun x => Torus.expectation x k F) := by
  have w₀ : 0 ≤ D := le_trans (by positivity) w
  induction h generalizing n F with
  | zero => exact fun x e => l x e n b₀ _ a
  | succ h ih =>
    refine ⟨fun x e => (l x e n (by omega) _ a).trans
      (mul_le_mul_of_nonneg_left (deriv_base u _) (by positivity)),
      fun x => 6*∑ z, localSlope k F z x,fun x e => local_slope a.word (p₀ x e) _,?_⟩
    let K := derivBill B h
    have y : 0 ≤ K := deriv_pos u h
    let C := 2^h*K*K+K
    have u₁ : 0 ≤ C := by unfold C; positivity
    have f₀ (z : Site N) : BJet s D h (A^(n+1)*C) (localSlope k F z) := by
      have e := ((ih a (by omega)).mul (ih (heated_site z) (by omega))
        (mul_nonneg (pow_nonneg u₀ _) y) (mul_nonneg (pow_nonneg u₀ _) y) w₀).sub
          (ih (a.charge z) (by omega))
      exact e.more w₀ (by unfold C K; exact le_of_eq (by ring))
    apply ((jet_sum w₀ univ _ f₀).scale 6).more w₀
    rw [card_univ,derivBill,show ‖(6:ℂ)‖ = 6 by norm_num]
    let V := (Fintype.card (Site N):ℝ)
    calc
      _ = V*A * (6*A^n*C) := by unfold V; ring
      _ ≤ D * (6*A^n*C) := mul_le_mul_of_nonneg_right w (by positivity)
      _ ≤ _ := by
        rw [show D*(6*A^n*C) = A^n*(6*C)*D by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left u) (pow_nonneg u₀ _)) w₀

end YMCS.Marked.Shell.LocalPhase
end
