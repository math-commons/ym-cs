import CloverShellMesh
/-! Only the moving outer collar of thickness twice the mesh can affect a conditional interior readout. -/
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

def far (ρ : ℝ) (x : Site N) := (Region (ρ + 2*width N) x)ᶜ

lemma shield (ρ : ℝ) (x : Site N) :
    Isolated (Region ρ x) (far ρ x) := by
  have g := width_pos N
  intro z i j
  by_cases e : Near (ρ + width N) x z
  · exact Or.inr ⟨fun d => d (enlarge e (by linarith)),
      fun d => d (enlarge (concatenate e (stride (fine_width _) z i)) (by linarith)),
      fun d => d (enlarge (concatenate e (stride (fine_width _) z j)) (by linarith))⟩
  exact Or.inl ⟨fun d => e (enlarge d (by linarith)),
    fun d => e (concatenate d (reverse (stride (fine_width _) z i))),
    fun d => e (concatenate d (reverse (stride (fine_width _) z j)))⟩

def stencilZone (x : Site N) := Region (3*width N) x

lemma stencil_Y (x : Site N) (β : ℝ) (p : Label) :
    Detached (stencilZone x)ᶜ (fun U => Y β U x p) := by
  intro U V
  have b := outside_leaf (S:=(stencilZone x)ᶜ) (x:=x) (fine_width N)
    (width_pos N) (fun _ h k => k h) U V
  simp only [Y,clover,b]

lemma stencil_Q (x : Site N) (a β : ℝ) (k : ℤ) (p : Label) :
    Detached (stencilZone x)ᶜ (localQ a β k p x) := by
  intro U V
  simp only [localQ,stencil_Y x β p U V]

def rim (ρ : ℝ) (x : Site N) := Region (ρ+2*width N) x \ Region ρ x

lemma collar_only (a : width N ≤ ρ) (b : Detached (stencilZone x)ᶜ f) (β : ℝ) :
    Detached (rim ρ x)ᶜ (relax (Region ρ x) β f) := by
  have d : far ρ x ⊆ (stencilZone x)ᶜ :=
    fun _ e h => e (enlarge h (by linarith))
  have t : (rim ρ x)ᶜ ⊆ Region ρ x ∪ far ρ x := by unfold rim far; tauto_set
  exact nested t (detached_union (relax_fixed _ _ _) (relax_away (shield ρ x) β (nested d b)))

end YMCS.Marked.Shell
end
