import SignedFiveSelectedDrive
/-! A family of accepted covariance sums agrees uniformly with the true response throughout each reference cell. -/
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

def profiled (k : ℤ) (R R₁ : Selection) (q : Mesh 1) (b : ℝ) :=
  if e : b ∈ betaCell q then chosenDiff k R R₁ (regrid q b e) else 0

def profiledWord (k : ℤ) (R : Selection) (p : Fin n → Label) (o : Observation 1 n) (b : ℝ) :=
  if e : b ∈ betaCell o.grid then chosenPoly k R (regrid o.grid b e) o.node p else 0

def WithinCell (q : Mesh 1) (f g : ℝ → ℂ) (j : ℕ) :=
  ∀ b ∈ betaCell q, ‖g b-f b‖ ≤ 2 / scaleCount q ^ j

theorem Reliable.cell_diff (a : Reliable k R) (a₁ : Reliable k R₁) (v : L ∈ sizes) (j : ℕ) :
    ∀ᶠ q in approach thermalNode L, WithinCell q (diffDrive k q) (profiled k R R₁ q) j := by
  have z := a₁.slope (L:=fun _ => 1) (fun _ => zero_lt_one) j
  filter_upwards [all_mesh (a.slope v j),all_mesh ((ref_grid_limit L).eventually z)]
    with q h₀ h₁ b e
  have t₀ := h₀ b e 0 (diag 0)
  have t₁ := h₁ b e 0 (diag 0)
  rw [re_beta] at t₀
  rw [show (refGrid (regrid q b e)).a = (regrid q b e).a from rfl,re_beta] at t₁
  rw [profiled,dif_pos e,chosenDiff,diffDrive,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add t₀ t₁).trans_eq ?_)
  change 1/scaleCount q^j + 1/scaleCount q^j = _
  ring

theorem Reliable.cell_poly (a : Reliable k R) (v : X.1 ∈ sizes) (p : Fin n → Label) (j : ℕ) :
    ∀ᶠ o in approach fieldNode X, WithinCell o.grid (polyDrive k o.node p univ (fun _ => 1))
      (profiledWord k R p o) j := by
  filter_upwards [(grid_tends X).eventually (all_mesh (a.poly v n j))] with o h₀ b e
  have t₀ := h₀ b e o.node p
  rw [re_beta] at t₀
  rw [profiledWord,dif_pos e]
  exact t₀.trans (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg (count_positive _).le _))

end YMCS.Marked.Shell.LocalPhase
end
