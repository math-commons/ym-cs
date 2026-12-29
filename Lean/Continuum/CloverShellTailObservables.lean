import CloverShellTailPass
/-! Transfer the real diagonal estimate and the centered product tests, preserving positions, labels, nearest choices and level. -/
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

def maskFirst (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) :=
  localRatio p m₀ ρ θ q (diagonalMark k q)

def maskWord (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (P : Fin n → Label)
    (o : Observation 1 n) :=
  localRatio p m₀ ρ θ o.grid (productMark k o.grid P o.node)

theorem mask_first (r : Regime p m₀ ρ) (t : MaskedWindow p m₀ ρ L)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) {z : ℂ} :
    Tendsto (fun q => (firstReal k q : ℂ)) (aligned l θ L) (𝓝 z) ↔
      Tendsto (maskFirst p m₀ ρ θ) (aligned l θ L) (𝓝 z) := by
  have x : Tendsto id (aligned l θ L) (approach thermalNode L) := tendsto_id.mono_left inf_le_left
  have d : ∀ᶠ q in aligned l θ L, Divisible l θ q :=
    (tendsto_principal.mp (tendsto_id.mono_left (show aligned l θ L ≤
      Filter.principal {q | Divisible l θ q} from inf_le_right)))
  have u := local_limit r t a c w x d (diagonalMark k) (diagonal_cont k) (z:=z)
  simp only [id_eq,diagonal_read] at u
  exact u

theorem mask_word (r : Regime p m₀ ρ) (t : MaskedWindow p m₀ ρ X.1)
    (a : 0 ≤ θ) (c : θ < 1) (w : X ∈ separated n) (P : Fin n → Label) {z : ℂ} :
    Tendsto (localRead k P) (strideNode (blockPower l.val θ) univ X) (𝓝 z) ↔
      Tendsto (maskWord p m₀ ρ θ P) (strideNode (blockPower l.val θ) univ X) (𝓝 z) := by
  let G := strideNode (blockPower l.val θ) univ X
  have v : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) := tendsto_comap
  have m : Tendsto Observation.grid (approach (fieldNode (R:=1)) X)
      (approach thermalNode X.1) :=
    tendsto_comap_iff.mpr (v.fst_nhds.prodMk_nhds v.snd_nhds.fst_nhds)
  have x := m.mono_left (stride_le (blockPower l.val θ) univ X)
  have h : X.1 ∈ sizes := w.1
  have d : ∀ᶠ o in G, Divisible l θ o.grid := by
    filter_upwards [on_stride (tendsto_id : Tendsto id G
      (strideNode (blockPower l.val θ) univ X))] with o t i
    exact t i (mem_univ _)
  have u := local_limit r t a c h x d (fun o => productMark k o.grid P o.node)
    (fun _ => product_cont _ _ _ _) (z:=z)
  exact u
end MarkFlow

end YMCS.Marked.Shell
end
