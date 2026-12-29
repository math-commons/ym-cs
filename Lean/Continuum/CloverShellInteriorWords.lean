import CloverShellInteriorPairs
/-! Arbitrary arity and all separated site placements use the very same chart, including the local means. -/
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
open Real
variable {P : ℝ}
variable {rule : Protection}
open Torus.Vacuum.Slice

variable {H H₁ : Reading}

lemma Matching.term (u : Matching l θ t H H₁) (w : X ∈ separated n) (P : Fin n → Label) :
    insideWord H P =ᶠ[strideNode (blockPower l.val θ) univ X] insideWord H₁ P := by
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
  have z : Tendsto Observation.grid G (aligned l θ X.1) :=
    tendsto_inf.mpr ⟨x,tendsto_principal.mpr d⟩
  filter_upwards [z.eventually (u _ y)] with o h
  exact h.word P o.node

lemma Matching.words (u : Matching l θ t H H₁) :
    BoxProducts l θ H ↔ BoxProducts l θ H₁ := by
  constructor <;> intro h n b P X w <;> obtain ⟨z,y⟩ := h n b P X w
  · exact ⟨z,y.congr' (u.term w P)⟩
  exact ⟨z,y.congr' (u.term w P).symm⟩

theorem chart_target (r : Regime p₀ m₀ ρ) (f : FaceRange p₀ m₀ ρ)
    (tr : Tracing p₀ γ D P₀ H₀) (b : 0 < t) (a : 0 ≤ θ) (c : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g 0 R ↔ BoxFirst l θ (chartRatio t p₀ m₀ ρ θ) ∧
      BoxProducts l θ (chartRatio t p₀ m₀ ρ θ) := by
  have u : Matching l θ t (coreRatio core p₀ m₀ ρ θ) (chartRatio t p₀ m₀ ρ θ) := by
    intro L w
    have x : Tendsto id (aligned l θ L) (approach thermalNode L) := tendsto_id.mono_left inf_le_left
    exact matches_event r tr b a c w x (tendsto_principal.mp
      (tendsto_id.mono_left (show aligned l θ L ≤
        Filter.principal {q | Divisible l θ q} from inf_le_right)))
  exact (core_criterion core r f tr a c hg hR).trans (and_congr u.first u.words)

end MarkFlow

end YMCS.Marked.Shell
end
