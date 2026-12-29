import CloverShellAcceptedCompare
/-! Admissible signed channels exist for every sufficiently fine parent, uniformly over deeper refinements past a threshold depending on the parent. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}

def MatchedAt (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (o : Mesh 1) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∀ b m : ℕ, d ≤ b → d ≤ m →
    ∀ q s, Refines l b o q → Refines l m o s →
    ∃ (J I : Laws o.sides) (A₁ : Channel q.sides o.sides) (A₂ : Channel s.sides o.sides),
      Matched p m₀ ρ b m (beta 1 o.a) q s A₁ A₂ J I ε

theorem matched_mesh (ht : 0 < τ) :
    ∃ L₀ : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (m₀ : ℕ+) (ρ V : ℝ),
        Regime r.setup m₀ ρ ∧ 0 < V ∧ ∀ L ∈ sizes, boxRatio L < V →
          ∀ᶠ o : Mesh 1 in approach thermalNode L, MatchedAt r.setup m₀ ρ o := by
  obtain ⟨L₀,h⟩ := signed_guarded ht
  refine ⟨L₀,fun l a b t k => ?_⟩
  obtain ⟨r,m₀,ρ,V,reg,v,ok⟩ := h l a b t k
  refine ⟨r,m₀,ρ,V,reg,v,fun L w g => ?_⟩
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨δ,j,y⟩ := floor_limit w x
  obtain ⟨B₁,_,u⟩ := ok δ j
  filter_upwards [y,(ratio_limit x).eventually (gt_mem_nhds g),
    (large_beta (spacing L)).eventually (eventually_ge_atTop B₁)] with o i z f ε e
  have s : WindowSize δ V (beta 1 o.a) o.sides :=
    ⟨i,(div_le_iff₀ (pow_pos (beta_pos o) _)).mp z.le⟩
  obtain ⟨d,pass⟩ := u (beta 1 o.a) o.sides ε e
  refine ⟨d,fun n m j₁ j₂ q s₀ Q S => ?_⟩
  obtain ⟨J,I,A₁,A₂,_,_,v,b₁,b₂⟩ := pass _ f le_rfl s n m j₁ j₂ q s₀ Q.sides S.sides Q.temp S.temp
  exact ⟨J,I,A₁,A₂,v,b₁,b₂⟩
end MarkFlow

end YMCS.Marked.Shell
end
