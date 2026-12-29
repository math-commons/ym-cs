import CloverShellBridge
/-! Retain cancellations by moving the signed density before comparing weighted remainders. -/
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

def priceMove (e : Tiles n → ℝ) (P D : Tiles n → ℂ) (K : Plan n) (Q : Tiles n → ℂ) :=
  cost e P (source K) + action K Q + cost e (dest K) D

theorem movement {K : Plan n} {D : Tiles n → ℂ} (v : Continuous K)
    (b : Continuous P) (d : Continuous D) (h : Continuous Q) (a : Continuous e)
    (u : ∀ W, ‖Q W‖ ≤ e W) :
    ‖charge P Q - charge D Q‖ ≤ priceMove e P D K Q := by
  have w := norm_sub_le_norm_sub_add_norm_sub (charge P Q) (charge (dest K) Q) (charge D Q)
  have r := norm_sub_le_norm_sub_add_norm_sub (charge P Q) (charge (source K) Q) (charge (dest K) Q)
  exact w.trans (add_le_add
    (r.trans (add_le_add (cost_bound b (source_cont v) h a u) (transport v h)))
    (cost_bound (dest_cont v) d h a u))

def Relocated (l : Filter ι) (A : ι → Tiles n → ℂ) (e : Tiles n → ℝ) (Q : Tiles n → ℂ) :=
  ∃ K : ι × ι → Plan n, (∀ s, Continuous (K s)) ∧
    Tendsto (fun s : ι × ι => priceMove e (A s.1) (A s.2) (K s) Q) (l ×ˢ l) (𝓝 0)

theorem moving_compare (b : ∀ i, Continuous (A i)) (h : Continuous Q) (a : Continuous e)
    (u : ∀ W, ‖Q W‖ ≤ e W) (q : Relocated l₀ A e Q) :
    ∃ z, Tendsto (fun s => charge (A s) Q) l₀ (𝓝 z) := by
  rcases l₀.eq_or_neBot with g|g
  · exact ⟨0,by rw [g]; exact tendsto_bot⟩
  obtain ⟨K,v,t⟩ := q
  apply cauchy_map_iff_exists_tendsto.mp
  rw [cauchy_map_iff',tendsto_uniformity_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [dist_eq_norm]
    exact movement (v s) (b s.1) (b s.2) h a u) t

end YMCS.Marked.Shell
end
