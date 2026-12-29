import CloverShellSufficient
/-! On the common domain a signed continuous transport kernel can compare different grids even when their densities concentrate. -/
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

abbrev Plan (n : ℕ) := Tiles n × Tiles n → ℂ
def source (K : Plan n) (U : Tiles n) := ∫ V, K (U,V) ∂white n
def dest (K : Plan n) (V : Tiles n) := ∫ U, K (U,V) ∂white n
def action (K : Plan n) (Q : Tiles n → ℂ) :=
  ∫ s, ‖K s‖ * ‖Q s.1 - Q s.2‖ ∂(white n).prod (white n)

lemma source_cont {K : Plan n} (a : Continuous K) :
    Continuous (source K) := by
  have h := continuous_parametric_integral_of_continuous (μ:=white n)
    (f:=fun U V => K (U,V)) a (isCompact_univ (X:=Tiles n))
  rw [Measure.restrict_univ] at h
  exact h

lemma dest_cont {K : Plan n} (a : Continuous K) :
    Continuous (dest K) :=
  source_cont (K:=fun s => K (s.2,s.1)) (a.comp (continuous_snd.prodMk continuous_fst))

theorem transport {K : Plan n} (a : Continuous K) (h : Continuous Q) :
    ‖charge (source K) Q - charge (dest K) Q‖ ≤ action K Q := by
  let μ := (white n).prod (white n)
  have f : Integrable (fun s => K s * Q s.1) μ :=
    (a.mul (h.comp continuous_fst)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have g : Integrable (fun s => K s * Q s.2) μ :=
    (a.mul (h.comp continuous_snd)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have x : (∫ s, K s * Q s.1 ∂μ) = charge (source K) Q := by
    rw [integral_prod _ f]
    simp only [integral_mul_const,charge,source]
  have y : (∫ s, K s * Q s.2 ∂μ) = charge (dest K) Q := by
    rw [integral_prod_symm _ g]
    simp only [integral_mul_const,charge,dest]
  rw [← x,← y,← integral_sub f g]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [← mul_sub,norm_mul,action,μ]

end YMCS.Marked.Shell
end
