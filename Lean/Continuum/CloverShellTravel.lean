import CloverShellChange
/-! The signed transport price retains a local plaquette weight on every undisplaced factor. -/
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

lemma feature_cont (i : Fin n) (p : Label) : Continuous (feature i p) := by
  rw [show feature i p = probe p ∘ restrictOne i from funext (feature_eq i p)]
  exact (probe_cont p).comp (restrict_cont i)

lemma travel_cont (p : Fin n → Label) :
    Continuous (fun s : Tiles n × Tiles n => travel p s.1 s.2) := by
  refine continuous_finsetSum _ fun i _ => Continuous.mul
    (((feature_cont i (p i)).comp continuous_fst).sub
      ((feature_cont i (p i)).comp continuous_snd)).norm ?_
  refine continuous_finsetProd _ fun j _ => ?_
  by_cases v : j.val < i.val
  · simp only [if_pos v]
    exact (envelope_cont.comp (restrict_cont j)).comp continuous_snd
  simp only [if_neg v]
  exact (envelope_cont.comp (restrict_cont j)).comp continuous_fst

theorem action_le {K : Plan n} (b : Continuous K) (p : Fin n → Label) :
    action K (tensor p) ≤ ∫ s, ‖K s‖ * travel p s.1 s.2 ∂(white n).prod (white n) := by
  have h := tensor_cont p
  have c : Continuous (fun s => ‖K s‖ * ‖tensor p s.1 - tensor p s.2‖) :=
    b.norm.mul ((h.comp continuous_fst).sub (h.comp continuous_snd)).norm
  exact integral_mono (c.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((b.norm.mul (travel_cont p)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun s => mul_le_mul_of_nonneg_left (travel_bound p s.1 s.2) (norm_nonneg _))

end YMCS.Marked.Shell
end
