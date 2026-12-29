import CloverShellTower
/-! The signed change between two exterior readouts uses only the two boundary collars, regardless of volume. -/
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

def outside (ρ : ℝ) (c : Fin n → Site N) := (⋃ i, rim ρ (c i))ᶜ

lemma surface_only (a : width N ≤ ρ) (g : ∀ i, Detached (stencilZone (c i))ᶜ (F i)) (β : ℝ) :
    Detached (outside ρ c) (surface ρ β c F) := by
  refine detached_prod (F:=fun i => relax (areas ρ c i) β (F i)) univ fun i _ =>
    nested ?_ (collar_only a (g i) β)
  exact fun _ e v => e (Set.mem_iUnion.mpr ⟨i,v⟩)

def twoRims (ρ σ : ℝ) (c : Fin n → Site N) := outside ρ c ∩ outside σ c

def shellMass (ρ σ β : ℝ) (k : ℤ) (c : Fin n → Site N) :=
  massAt (twoRims ρ σ c) β k -
    massAt ((⋃ i, areas σ c i) ∪ twoRims ρ σ c) β k

theorem annulus_bound (a : width N ≤ ρ) (q : ρ ≤ σ)
    (d : Islands (areas ρ c) F) (e : Islands (areas σ c) F)
    (g : ∀ i, Detached (stencilZone (c i))ᶜ (F i)) (p : 0 ≤ β) (k : ℤ) :
    ‖expectation β k (surface ρ β c F) - expectation β k (surface σ β c F)‖^2 ≤
      shellMass ρ σ β k c * (powerAt ρ β c F - powerAt σ β c F) :=
  loss_bound p k (double q d e β)
    (nested Set.inter_subset_left (surface_only a g β))
    (nested Set.inter_subset_right (surface_only (a.trans q) g β))

end YMCS.Marked.Shell
end
