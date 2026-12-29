import SignedFiveResolution
/-! Explicit finite computations of the two integrated responses at the retained laws. -/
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

variable {g₁ : ℝ → ℂ}

def finiteDiag (k : ℤ) (R R₁ : Selection) (j : ℕ) (q : Mesh 1) :=
  microScale (beta 1 q.a)^1 * finiteResponse q (panels q 1 j) (profiled k R R₁ q)

def finiteWord (k : ℤ) (R : Selection) (j : ℕ) (p : Fin n → Label) (o : Observation 1 n) :=
  microScale (beta 1 o.grid.a)^n * finiteResponse o.grid (panels o.grid n j) (profiledWord k R p o)

theorem Reliable.finite_diag (a : Reliable k R) (a₀ : Reliable k R₁)
    (v₁ : L ∈ sizes) (j : ℕ) :
    ∃ K : ℝ, ∀ᶠ q in approach thermalNode L,
      ‖diagShift k q - finiteDiag k R R₁ j q‖ ≤ K / scaleCount q ^ j := by
  obtain ⟨C,u₁,e⟩ := diag_modulus k v₁
  refine ⟨recBill C 1,?_⟩
  filter_upwards [e,a.cell_diff a₀ v₁ (4*1+j)] with q s₀ b₀
  have t₀ := projection_cost (n:=1) (j:=j) s₀ b₀ u₁
  rw [diagShift,diag_integral k q (cell_pos (hub_in _)) (cell_pos (cell_in _)),finiteDiag]
  simpa only [pow_one] using t₀

theorem Reliable.finite_word (a : Reliable k R)
    (v₁ : X.1 ∈ sizes) (p : Fin n → Label) (j : ℕ) :
    ∃ K : ℝ, ∀ᶠ o in approach fieldNode X,
      ‖wordShift k p o - finiteWord k R j p o‖ ≤ K / scaleCount o.grid ^ j := by
  obtain ⟨C,u₁,e⟩ := poly_modulus k v₁ n
  refine ⟨recBill C n,?_⟩
  filter_upwards [(grid_tends X).eventually e,a.cell_poly v₁ p (4*n+j)] with o f₀ g₀
  rw [wordShift,poly_integral k o.node p (cell_pos (hub_in _)) (cell_pos (cell_in _)),finiteWord]
  exact projection_cost (n:=n) (j:=j) (f₀ o.node p) g₀ u₁

end YMCS.Marked.Shell.LocalPhase
end
