import CloverShellTailCriterion
/-! The full zero level criterion needs only regular ratios. At every signed level the corrected rule supplies its own local centering in the volume window. -/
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
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

lemma signed_inside_word (r : Regime p m₀ ρ) (t : MaskedWindow p m₀ ρ X.1)
    (a : 0 ≤ θ) (c : θ < 1) (h : 0 < n) (w : X ∈ separated n) (P : Fin n → Label) {z : ℂ} :
    Tendsto (localRead k P) (strideNode (blockPower l.val θ) univ X) (𝓝 z) ↔
      Tendsto (insideWord (localRatio p m₀ ρ θ) P)
        (strideNode (blockPower l.val θ) univ X) (𝓝 z) := by
  let G := strideNode (blockPower l.val θ) univ X
  have v : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) := tendsto_comap
  have m : Tendsto Observation.grid (approach (fieldNode (R:=1)) X)
      (approach thermalNode X.1) :=
    tendsto_comap_iff.mpr (v.fst_nhds.prodMk_nhds v.snd_nhds.fst_nhds)
  have x := m.mono_left (stride_le (blockPower l.val θ) univ X)
  have y : X.1 ∈ sizes := w.1
  have d : ∀ᶠ o in G, Divisible l θ o.grid := by
    filter_upwards [on_stride (tendsto_id : Tendsto id G
      (strideNode (blockPower l.val θ) univ X))] with o t i
    exact t i (mem_univ _)
  exact (full_signed r t a c y x d).word (O:=id) y x h P

theorem plain_recipe (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ (r : Recipe l τ 0) (m₀ : ℕ+) (ρ : ℝ), Regime r.setup m₀ ρ ∧
        ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ g R : ℝ, 0 < g → 0 < R →
          (FixedTorusLimit g 0 R ↔ BoxFirst l θ (plainRead r.setup m₀ ρ θ) ∧
            BoxProducts l θ (plainRead r.setup m₀ ρ θ)) := by
  obtain ⟨L,u⟩ := signed_regime ht
  refine ⟨L,fun l o b z => ?_⟩
  obtain ⟨r,_,_,m₀,ρ,tr,_,a⟩ := u l o b z 0
  exact ⟨r,m₀,ρ,a,fun _ h y _ _ hg hR => plain_criterion a tr h y hg hR⟩
end MarkFlow

end YMCS.Marked.Shell
end
