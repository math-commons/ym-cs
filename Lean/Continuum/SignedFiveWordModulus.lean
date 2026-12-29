import SignedFiveSlopeModulus
/-! The bound on unscaled centered products is uniform over labels and node placements at fixed order. -/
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

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

theorem poly_modulus (k : ℤ) (l : L ∈ sizes) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in approach thermalNode L, ∀ (x : Fin n → Site q.sides)
      (p : Fin n → Label), Tangent q (C * scaleCount q ^ 4)
      (polyWord k x p univ (fun _ => 1)) (polyDrive k x p univ (fun _ => 1)) := by
  let d := n+2
  obtain ⟨V,u₁,r₀⟩ := pays_eventually L
  obtain ⟨B,v₁,e⟩ := hot_census k l (show 0 < d by unfold d; omega)
  have z₁ := zero_le_one.trans (heat_ge d)
  have w₁ := word_fee_pos (deriv_pos v₁ 2) 2 n
  refine ⟨heatFee d ^ n * wordFee (derivBill B 2) 2 n * (V * heatFee d)^2,by positivity,?_⟩
  filter_upwards [r₀,wide_eventually l,e] with q y a g₁ x p
  have t₀ := div_nonneg z₁ (count_positive q).le
  have j₀ := hot_center (x:=x) (p:=p) (S:=univ) (h:=2) (fun _ => cell_pos)
    t₀ v₁ a (heat_count q y d) g₁ continuous_const Heated.empty (by simp [d])
  rw [card_univ,Fintype.card_fin,zero_add] at j₀
  have s₀ := j₀.more (zero_le_one.trans (heat_scale_ge q u₁ d))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t₀ (hot_small q d) n) w₁)
  apply (secant_bound (g:=polyDrive k x p univ (fun _ => 1)) s₀ (by positivity) (fun _ b =>
    drive_derivative k (cell_pos b) continuous_const (fun _ => norm_one.le))).more
  exact le_of_eq (by ring)

end YMCS.Marked.Shell.LocalPhase
end
