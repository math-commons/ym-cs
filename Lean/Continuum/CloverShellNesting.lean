import CloverShellComparison
/-! Every separated shell pair contributes at most its increment of globally nested mass. -/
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

def cores (ρ : ℝ) (c : Fin n → Site N) := ⋃ i, areas ρ c i

lemma cores_mono (q : ρ ≤ σ) (c : Fin n → Site N) : cores ρ c ⊆ cores σ c :=
  Set.iUnion_mono fun _ _ e => enlarge e q

lemma clear_sub {i j : Axis} (a : S ⊆ T) (b : clear T x i j) : clear S x i j :=
  ⟨fun e => b.1 (a e),fun e => b.2.1 (a e),fun e => b.2.2 (a e)⟩

lemma outside_safe (ρ : ℝ) (c : Fin n → Site N) (a : T ⊆ outside ρ c) :
    Isolated (T \ cores ρ c) (cores ρ c) := by
  intro z i j
  by_cases b : clear (T \ cores ρ c) z i j
  · exact Or.inl b
  have q (l : Fin n) : clear (areas ρ c l) z i j := by
    have v : T \ cores ρ c ⊆ far ρ (c l) := by
      intro y e h
      exact a e.1 (Set.mem_iUnion.mpr ⟨l,h,fun u => e.2 (Set.mem_iUnion.mpr ⟨l,u⟩)⟩)
    exact (shield ρ (c l) z i j).resolve_right fun u => b (clear_sub v u)
  simp only [cores,clear,Set.mem_iUnion,not_exists]
  exact Or.inr ⟨fun l => (q l).1,fun l => (q l).2.1,fun l => (q l).2.2⟩

end YMCS.Marked.Shell
end
