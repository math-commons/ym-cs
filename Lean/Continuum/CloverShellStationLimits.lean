import CloverShellStationAdapt
/-! Transfer both level-zero target statements using the own means of the selected rules. -/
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

open Forest (Tall)
variable {r b : ℝ} {hr : 0 ≤ r} {plan₀ : Sequence l τ hr b t}
variable {win : Window l M} {δ : ℝ}
theorem full_adapt (z₀ : Mesh 1 → Protection) (r : Regime p₀ m₀ ρ) (f : FaceRange p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) :
    Resolves Q G 0 (adaptRatio z₀ p₀ m₀ ρ θ) := by
  intro T h b K u g z
  exact sharp_adapt z₀ r f tr a c w x d T h u g zero_le_one z

lemma across_adapt (z₀ : Mesh 1 → Protection) (r : Regime p₀ m₀ ρ) (f : FaceRange p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) : Across l θ 0 (adaptRatio z₀ p₀ m₀ ρ θ) := by
  intro L w
  have x : Tendsto id (aligned l θ L) (approach thermalNode L) := tendsto_id.mono_left inf_le_left
  exact full_adapt z₀ r f tr a c w x (tendsto_principal.mp
    (tendsto_id.mono_left (show aligned l θ L ≤
      Filter.principal {q | Divisible l θ q} from inf_le_right)))

lemma adapt_word (z₀ : Mesh 1 → Protection) (r : Regime p₀ m₀ ρ) (f : FaceRange p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (h : 0 < n) (w : X ∈ separated n) (P : Fin n → Label) {z : ℂ} :
    Tendsto (localRead 0 P) (strideNode (blockPower l.val θ) univ X) (𝓝 z) ↔
      Tendsto (insideWord (adaptRatio z₀ p₀ m₀ ρ θ) P)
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
  exact (full_adapt z₀ r f tr a c y x d).word (O:=id) y x h P

theorem adapt_criterion (z₀ : Mesh 1 → Protection) (r : Regime p₀ m₀ ρ) (f : FaceRange p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g 0 R ↔
      BoxFirst l θ (adaptRatio z₀ p₀ m₀ ρ θ) ∧ BoxProducts l θ (adaptRatio z₀ p₀ m₀ ρ θ) := by
  refine (reduced_abs 0 hg hR).trans ?_
  refine and_congr (box_iff (m:=0) (across_adapt z₀ r f tr a c) r.two a c)
    ((stride_all 0 (w:=blockPower l.val θ) (radix_scale r.two a c)).trans ?_)
  constructor <;> intro t n h P X w <;> obtain ⟨z,ff⟩ := t n h P X w
  · exact ⟨z,(adapt_word z₀ r f tr a c (by omega) w P).mp ff⟩
  exact ⟨z,(adapt_word z₀ r f tr a c (by omega) w P).mpr ff⟩


end MarkFlow

end YMCS.Marked.Shell
end
