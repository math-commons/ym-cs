import CloverShellTailApprox
/-! Transfer the actual real difference and all separated locally centered products to the regular integrations. -/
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

def regularFirst (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) :=
  regularRead p m₀ ρ θ q (diagonalMark k q)

def regularWord (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (P : Fin n → Label)
    (o : Observation 1 n) :=
  regularRead p m₀ ρ θ o.grid (productMark k o.grid P o.node)

theorem regular_diagonal (r : Regime p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) {z : ℂ} :
    Tendsto (fun q => (firstReal 0 q : ℂ)) (aligned l θ L) (𝓝 z) ↔
      Tendsto (regularFirst p₀ m₀ ρ θ) (aligned l θ L) (𝓝 z) := by
  have x : Tendsto id (aligned l θ L) (approach thermalNode L) := tendsto_id.mono_left inf_le_left
  have d : ∀ᶠ q in aligned l θ L, Divisible l θ q :=
    (tendsto_principal.mp (tendsto_id.mono_left (show aligned l θ L ≤
      Filter.principal {q | Divisible l θ q} from inf_le_right)))
  apply agree_limit
  have u := regular_limit r tr a c w x d (diagonalMark 0) (diagonal_cont 0)
    (by norm_num : (0:ℝ) < 17) (j:=4) ((x.eventually (global_marks 0 w)).mono fun _ b => b.1)
  simpa only [id_eq,diagonal_read,regularFirst] using u

def RegularProducts (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, ∀ X ∈ separated n, ∃ z,
    Tendsto (regularWord p m₀ ρ θ P) (strideNode (blockPower l.val θ) univ X) (𝓝 z)

theorem regular_factor (r : Regime p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : X ∈ separated n) (P : Fin n → Label) {z : ℂ} :
    Tendsto (localRead 0 P) (strideNode (blockPower l.val θ) univ X) (𝓝 z) ↔
      Tendsto (regularWord p₀ m₀ ρ θ P) (strideNode (blockPower l.val θ) univ X) (𝓝 z) := by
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
  apply agree_limit
  exact regular_limit r tr a c h x d (fun o => productMark 0 o.grid P o.node)
    (fun _ => product_cont _ _ _ _) (by positivity : (0:ℝ) < 17^n)
    (j:=4*n) ((x.eventually (global_marks 0 h)).mono fun o b => b.2 _ P o.node)

theorem regular_products (r : Regime p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) :
    OnStride (blockPower l.val θ) 0 univ ↔ RegularProducts p₀ m₀ ρ θ := by
  constructor <;> intro t n h P X w <;> obtain ⟨z,g⟩ := t n h P X w
  · exact ⟨z,(regular_factor r tr a c w P).mp g⟩
  exact ⟨z,(regular_factor r tr a c w P).mpr g⟩
end MarkFlow

end YMCS.Marked.Shell
end
