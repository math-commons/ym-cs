import CloverShellMoving
/-! Successive joint exterior fields form nested orthogonal projections. Total loss of power telescopes. -/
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

lemma projects_tower (e : S ⊆ T) (b : Projects S β f h) (d : Projects T β f D) :
    Projects T β h D := by
  refine ⟨b.dst,d.dst,d.fixed,?_⟩
  intro u a t
  exact (b.test _ a (nested e t)).symm.trans (d.test _ a t)

def areas (ρ : ℝ) (c : Fin n → Site N) (i : Fin n) := Region ρ (c i)
def surface (ρ β : ℝ) (c : Fin n → Site N) (F : Fin n → Field N → ℂ) :=
  blurred (areas ρ c) F β

theorem double (q : ρ ≤ σ) (d : Islands (areas ρ c) F) (e : Islands (areas σ c) F)
    (β : ℝ) :
    Projects (⋃ i, areas σ c i) β (surface ρ β c F) (surface σ β c F) := by
  refine projects_tower ?_ (projects_product d β) (projects_product e β)
  exact Set.iUnion_mono fun i _ u => enlarge u q

def powerAt (ρ β : ℝ) (c : Fin n → Site N) (F : Fin n → Field N → ℂ) :=
  power β (surface ρ β c F)

theorem surface_energy (q : ρ ≤ σ) (d : Islands (areas ρ c) F) (e : Islands (areas σ c) F)
    (p : 0 ≤ β) :
    power β (fun U => surface ρ β c F U - surface σ β c F U) =
      powerAt ρ β c F - powerAt σ β c F :=
  projection_power (double q d e β) p

end YMCS.Marked.Shell
end
