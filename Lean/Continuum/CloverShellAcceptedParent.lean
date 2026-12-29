import CloverShellAcceptedBase
/-! On every approach and at every depth, all eligible histories obey the layer estimate in positive reference units. -/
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

def Funded (p : Setup l τ k) (m₀ : ℕ+) (ρ F : ℝ) (M : Shape) :=
  Forest.Tall p.m M ∧ p.B ≤ F ∧ Suitable p m₀ ρ F M ∧
    Real.log 2 ≤ Forest.rejectionRate l ρ * F ∧
    ∀ {n : ℕ} {N : Shape} {W : Laws N} {I J : Laws M},
      Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J →
      (Forest.exterior M p.r₀).rare W I (Forest.rejectionRate l ρ * F)

theorem Regime.funded (r : Regime p m₀ ρ) (w : L ∈ sizes) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Funded p m₀ ρ (beta 1 o.a) o.sides := by
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨δ,j,y⟩ := floor_limit w x
  obtain ⟨V,H⟩ := exists_gt (max (boxRatio L) 0)
  obtain ⟨g,v⟩ := max_lt_iff.mp H
  have b := large_beta (spacing L)
  have u := r.saving
  have d : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  filter_upwards [y,(ratio_limit x).eventually (gt_mem_nhds g),
    b.eventually (r.suitable j v),b.eventually (higher (Real.log 2) d),
    b.eventually (rare_cap r.base u V j r.range),b.eventually (eventually_ge_atTop p.B)]
    with o i z h t c f
  have s : WindowSize δ V (beta 1 o.a) o.sides :=
    ⟨i,(div_le_iff₀ (pow_pos (beta_pos o) _)).mp z.le⟩
  obtain ⟨a,b⟩ := h _ s
  refine ⟨a,f,b,t,?_⟩
  intro n N W I J y
  exact c _ s n y y.process y.original.1 y.original.2.1

lemma Funded.eligible (a : Funded p m₀ ρ F M) (r : Regime p m₀ ρ)
    (t : Eligible p m₀ ρ n F q J A₁) : Imposed p ρ F q A₁ := by
  obtain ⟨I,z⟩ := t.linked
  exact impose r a.2.2.1 a.2.2.2.1 z (a.2.2.2.2 z.forward)

end MarkFlow

end YMCS.Marked.Shell
end
