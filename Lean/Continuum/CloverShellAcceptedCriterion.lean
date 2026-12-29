import CloverShellAcceptedApprox
/-! On the divisible subfilter at level zero the clover limits agree exactly with limits of the stopped integrals. -/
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

def aligned (l : ℕ+) (θ : ℝ) (L : Period) :=
  approach (thermalNode (R:=1)) L ⊓ Filter.principal {q | Divisible l θ q}

def keptFirst (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) :=
  stoppedRead p m₀ ρ θ q (diagonalMark k q)

def keptWord (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (P : Fin n → Label)
    (o : Observation 1 n) :=
  stoppedRead p m₀ ρ θ o.grid (productMark k o.grid P o.node)

lemma agree_limit {f g : ι → ℂ} {z : ℂ} (x : Tendsto (fun i => f i - g i) G (𝓝 0)) :
    Tendsto f G (𝓝 z) ↔ Tendsto g G (𝓝 z) := by
  constructor
  · intro a
    have y := a.sub x
    simp only [sub_sub_cancel,sub_zero] at y
    exact y
  intro a
  have y := x.add a
  simp only [sub_add_cancel,zero_add] at y
  exact y

theorem aligned_first (r : Regime p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) {z : ℂ} :
    Tendsto (fun q => (firstReal 0 q : ℂ)) (aligned l θ L) (𝓝 z) ↔
      Tendsto (keptFirst p₀ m₀ ρ θ) (aligned l θ L) (𝓝 z) := by
  have x : Tendsto id (aligned l θ L) (approach thermalNode L) := tendsto_id.mono_left inf_le_left
  have d : ∀ᶠ q in aligned l θ L, Divisible l θ q :=
    (tendsto_principal.mp (tendsto_id.mono_left (show aligned l θ L ≤
      Filter.principal {q | Divisible l θ q} from inf_le_right)))
  apply agree_limit
  have u := stopped_limit r tr a c w x d (diagonalMark 0) (diagonal_cont 0)
    (by norm_num : (0:ℝ) < 17) (j:=4) ((x.eventually (global_marks 0 w)).mono fun _ b => b.1)
  simpa only [id_eq,diagonal_read,keptFirst] using u

end MarkFlow

end YMCS.Marked.Shell
end
