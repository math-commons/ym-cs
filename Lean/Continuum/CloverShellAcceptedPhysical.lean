import CloverShellAcceptedClover
/-! One fixed positive volume window works for every depth and every arity of the two marked tests, with the excesses kept explicit. -/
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

def ComparisonsAll (p : Setup l τ k) (m₀ : ℕ+) (ρ δ : ℝ) (o : Mesh 1) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∀ b m : ℕ, d ≤ b → d ≤ m →
    ∀ q s, Refines l b o q → Refines l m o s →
    ∃ (J I : Laws o.sides) (A₁ : Channel q.sides o.sides) (A₂ : Channel s.sides o.sides),
      Matched p m₀ ρ b m (beta 1 o.a) q s A₁ A₂ J I ε ∧
      Joint p ρ (beta 1 o.a) q s A₁ A₂ J I ε δ

theorem physical_all (ht : 0 < τ) :
    ∃ L₀ : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (m₀ : ℕ+) (ρ V : ℝ),
        Regime r.setup m₀ ρ ∧ 0 < V ∧ ∀ L ∈ sizes, boxRatio L < V →
          ∀ δ : ℝ, 0 < δ →
          ∀ᶠ o : Mesh 1 in approach thermalNode L, ComparisonsAll r.setup m₀ ρ δ o := by
  obtain ⟨L₀,h⟩ := matched_mesh ht
  refine ⟨L₀,fun l a b t k => ?_⟩
  obtain ⟨r,m₀,ρ,V,reg,v,ok⟩ := h l a b t k
  refine ⟨r,m₀,ρ,V,reg,v,fun L w g δ e => ?_⟩
  have y := ((stopLoss_limit l reg.saving).comp (large_beta (spacing L))).const_mul 9
  rw [mul_zero] at y
  filter_upwards [ok L w g,y.eventually (gt_mem_nhds e)] with o m f ε z
  obtain ⟨d,pass⟩ := m ε z
  refine ⟨d,fun n m j₁ j₂ q s Q S => ?_⟩
  obtain ⟨J,I,A₁,A₂,c⟩ := pass n m j₁ j₂ q s Q S
  exact ⟨J,I,A₁,A₂,c,c.joint z.le f.le⟩

end MarkFlow

end YMCS.Marked.Shell
end
