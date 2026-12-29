import CloverShellFailRateRemainder
/-! For any pair of centered marks the first j layers enter with absolute constants and no unknown scalar ratio. -/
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

def residual (p : Setup l τ k) (j : ℕ) (q s : Mesh 1) (A₁ : Channel q.sides M)
    (A₂ : Channel s.sides M) (J I : Laws M) (ε : ℝ)
    (T₁ : Field q.sides → ℂ) (T₂ : Field s.sides → ℂ) :=
  let x := conditional A₁ (beta 1 q.a) k T₁
  let y := conditional A₂ (beta 1 s.a) k T₂
  (later p j s A₂ T₂ + 8 * later p j q A₁ T₁) +
    (averageCost p s I (fun U => y U - x U) + 8 * ε * averageCost p q J x)

theorem Chosen.replace (c : Chosen p m₀ ρ n m F q s A₁ A₂ J I ε) (e : 0 ≤ ε)
    (j : ℕ) (T₁ : Field q.sides → ℂ) (T₂ : Field s.sides → ℂ) :
    layerComparison p A₁ A₂ (beta 1 q.a) (beta 1 s.a) J I ε T₁ T₂ ≤
      (front (q:=s) k j A₂ T₂ + 8 * front (q:=q) k j A₁ T₁) +
        residual p j q s A₁ A₂ J I ε T₁ T₂ := by
  let x := conditional A₁ (beta 1 q.a) k T₁
  let y := conditional A₂ (beta 1 s.a) k T₂
  have d := average_eq p s I (fun U => y U - x U) c.fresh.origin
  have u := mul_le_mul_of_nonneg_left (c.weighted x) e
  rw [mul_left_comm] at u
  unfold layerComparison
  rw [mul_add,mul_add]
  refine (add_le_add le_rfl (add_le_add (add_le_add d.le u) (c.old_part T₁))).trans_eq ?_
  change layerPrice A₂ p.r₀ (beta 1 s.a) k T₂ / ‖num s k‖ + _ = _
  rw [layer_parts p j s,layer_parts p j q]
  unfold residual
  dsimp only [x,y]
  ring

end MarkFlow

end YMCS.Marked.Shell
end
