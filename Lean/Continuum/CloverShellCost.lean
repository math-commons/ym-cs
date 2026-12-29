import CloverShellEnvelope
/-! Weighted comparison of signed tile laws on the same fixed links, with the subtraction inside the integral. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}

def charge (P Q : Tiles n → ℂ) := ∫ W, P W * Q W ∂white n

def cost (e : Tiles n → ℝ) (P D : Tiles n → ℂ) :=
  ∫ W, ‖P W - D W‖ * e W ∂white n

lemma cost_bound {D : Tiles n → ℂ} (b : Continuous P) (d : Continuous D)
    (h : Continuous Q) (a : Continuous e) (u : ∀ W, ‖Q W‖ ≤ e W) :
    ‖charge P Q - charge D Q‖ ≤ cost e P D := by
  have x : Integrable (fun W => P W * Q W) (white n) := white_int (b.mul h)
  have y : Integrable (fun W => D W * Q W) (white n) := white_int (d.mul h)
  have z : Integrable (fun W => ‖P W-D W‖ * e W) (white n) :=
    ((b.sub d).norm.mul a).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [charge,charge,← integral_sub x y]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (x.sub y).norm z ?_)
  intro W
  simp only [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (u W) (norm_nonneg _)

def Matched (l : Filter ι) (A : ι → Tiles n → ℂ) (e : Tiles n → ℝ) :=
  Tendsto (fun s : ι × ι => cost e (A s.1) (A s.2)) (l ×ˢ l) (𝓝 0)

theorem compare (b : ∀ u, Continuous (A u)) (h : Continuous Q) (a : Continuous e)
    (u : ∀ W, ‖Q W‖ ≤ e W) (q : Matched l₀ A e) :
    ∃ z, Tendsto (fun s => charge (A s) Q) l₀ (𝓝 z) := by
  rcases l₀.eq_or_neBot with g|g
  · exact ⟨0,by rw [g]; exact tendsto_bot⟩
  apply cauchy_map_iff_exists_tendsto.mp
  rw [cauchy_map_iff',tendsto_uniformity_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [dist_eq_norm]
    exact cost_bound (b s.1) (b s.2) h a u) q

end YMCS.Marked.Shell
end
