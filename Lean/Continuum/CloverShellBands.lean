import CloverShellNesting
/-! A two-boundary estimate with simultaneous local and telescoping control. -/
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

def away (ρ : ℝ) (c : Fin n → Site N) := outside ρ c ∪ cores ρ c
def bands (ρ σ : ℝ) (c : Fin n → Site N) := away ρ c ∩ away σ c

def toll (ρ σ β : ℝ) (k : ℤ) (c : Fin n → Site N) :=
  massAt (bands ρ σ c) β k - massAt (cores σ c ∪ bands ρ σ c) β k

lemma toll_nn (ρ σ β : ℝ) (k : ℤ) (c : Fin n → Site N) :
    0 ≤ toll ρ σ β k c :=
  sub_nonneg.mpr (mass_mono Set.subset_union_right _ _)

theorem toll_le (q : ρ ≤ σ) (p : 0 ≤ β) (k : ℤ) (c : Fin n → Site N) :
    toll ρ σ β k c ≤ massAt (cores ρ c) β k - massAt (cores σ c) β k := by
  have j : cores ρ c ⊆ bands ρ σ c :=
    fun _ e => ⟨Or.inr e,Or.inr (cores_mono q c e)⟩
  refine localized_loss (cores_mono q c) j ?_ p k
  have r := outside_safe σ c (show outside σ c ⊆ outside σ c from Set.Subset.rfl)
  intro z i l
  refine (r z i l).imp_left (clear_sub ?_)
  exact fun _ h => ⟨h.1.2.resolve_right h.2,h.2⟩

lemma band_only (a : width N ≤ ρ) (d : Islands (areas ρ c) F)
    (g : ∀ i, Detached (stencilZone (c i))ᶜ (F i)) (β : ℝ) :
    Detached (away ρ c) (surface ρ β c F) :=
  detached_union (surface_only a g β) (blurred_fixed d β)

theorem band_bound (a : width N ≤ ρ) (q : ρ ≤ σ)
    (d : Islands (areas ρ c) F) (e : Islands (areas σ c) F)
    (g : ∀ i, Detached (stencilZone (c i))ᶜ (F i)) (p : 0 ≤ β) (k : ℤ) :
    ‖expectation β k (surface ρ β c F) - expectation β k (surface σ β c F)‖^2 ≤
      toll ρ σ β k c * (powerAt ρ β c F - powerAt σ β c F) :=
  loss_bound p k (double q d e β)
    (nested Set.inter_subset_left (band_only a d g β))
    (nested Set.inter_subset_right (band_only (a.trans q) e g β))

end YMCS.Marked.Shell
end
