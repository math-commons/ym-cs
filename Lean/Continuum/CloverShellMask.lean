import CloverShellFar
/-! Integrate all but the marked stencils and the moving boundary collars before computing the signed cost. -/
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

def mask (ρ : ℝ) (c : Fin n → Site N) :=
  (⋃ i, stencilZone (c i) ∪ rim ρ (c i))ᶜ

lemma mask_raw (c : Fin n → Site N) (ρ : ℝ)
    (g : ∀ i, Detached (stencilZone (c i))ᶜ (F i)) :
    Detached (mask ρ c) (bundle F) := by
  refine detached_prod (F:=F) univ fun i _ => nested ?_ (g i)
  exact fun _ e v => e (Set.mem_iUnion.mpr ⟨i,Or.inl v⟩)

lemma mask_outer (c : Fin n → Site N) (a : width N ≤ ρ)
    (g : ∀ i, Detached (stencilZone (c i))ᶜ (F i)) (β : ℝ) :
    Detached (mask ρ c) (blurred (fun i => Region ρ (c i)) F β) := by
  refine detached_prod (F:=fun i => relax (Region ρ (c i)) β (F i)) univ fun i _ =>
    nested ?_ (collar_only a (g i) β)
  exact fun _ e v => e (Set.mem_iUnion.mpr ⟨i,Or.inr v⟩)

lemma mask_union (c : Fin n → Site N) (a : 3*width N ≤ ρ) :
    (⋃ i, Region ρ (c i)) ∪ mask ρ c =
      (⋃ i, Region ρ (c i)) ∪ (⋃ i, rim ρ (c i))ᶜ := by
  ext z
  constructor
  · rintro (e|e)
    · exact Or.inl e
    refine Or.inr fun d => ?_
    obtain ⟨i,b⟩ := Set.mem_iUnion.mp d
    exact e (Set.mem_iUnion.mpr ⟨i,Or.inr b⟩)
  rintro (e|e)
  · exact Or.inl e
  by_cases w : z ∈ ⋃ i, Region ρ (c i)
  · exact Or.inl w
  refine Or.inr fun d => ?_
  obtain ⟨i,b⟩ := Set.mem_iUnion.mp d
  rcases b with y|y
  · exact w (Set.mem_iUnion.mpr ⟨i,enlarge y a⟩)
  exact e (Set.mem_iUnion.mpr ⟨i,y⟩)

end YMCS.Marked.Shell
end
