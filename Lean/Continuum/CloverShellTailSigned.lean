import CloverShellTailChoose
/-! Two finite errors in the original signed normalization. The denominator estimate uses no marked assumption. -/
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

def localNum (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  if h : ∃ A, MaskedAt p m₀ ρ θ q A then
    correctedRead p (priceRate l ρ) (beta 1 (parentAt l θ q).a) q (h.choose.trim p.r₀) T else 0

def localDen (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) :=
  if h : ∃ A, MaskedAt p m₀ ρ θ q A then partitionRatio p q (h.choose.trim p.r₀) else 0

def localRatio (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  if h : ∃ A, MaskedAt p m₀ ρ θ q A then
    ownRead p (priceRate l ρ) (beta 1 (parentAt l θ q).a) q (h.choose.trim p.r₀) T else 0

lemma local_ratio_eq (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ)
    (q : Mesh 1) (T : Field q.sides → ℂ) :
    localRatio p m₀ ρ θ q T = localNum p m₀ ρ θ q T / localDen p m₀ ρ θ q := by
  unfold localRatio localNum localDen
  split
  · exact own_eq .. 
  exact (zero_div _).symm

theorem local_errors (e : ∃ A, MaskedAt p m₀ ρ θ q A) (a : 0 < ρ) (h : Continuous T₁) :
    ‖expectation (beta 1 q.a) k T₁ - localNum p m₀ ρ θ q T₁‖ ≤
      stopLoss l (priceRate l ρ) (beta 1 (parentAt l θ q).a) ∧
    ‖localDen p m₀ ρ θ q - 1‖ ≤ 2 * allowance l (priceRate l ρ) (beta 1 (parentAt l θ q).a) := by
  obtain ⟨J,b,g⟩ := e.choose_spec.2
  rw [localNum,dif_pos e,localDen,dif_pos e]
  exact ⟨g.accuracy b h,g.ratio b (positive_rate l a) (beta_pos _).le⟩

end MarkFlow

end YMCS.Marked.Shell
end
