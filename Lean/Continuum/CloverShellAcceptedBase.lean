import CloverShellAcceptedFull
/-! At level zero the positive reference equals the full partition norm. Separate this specialization from general signed statements. -/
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

theorem zero_reference (q : Mesh 1) : (initLaw q 0).reference = ‖num q 0‖ := by
  let w := initLaw q 0
  have h : w.zP = w.zE := by
    simp [w,Laws.zE,Laws.zP,Laws.start,Torus.paired,Torus.determinant]
  have e : num q 0 = (w.zE : ℂ) := by
    simp only [num,Z,zero_density,integral_complex_ofReal]
    rfl
  have a : 0 < w.zE := (Laws.actual_positive _ _ _).1
  change Real.sqrt (w.zE * w.zP) = _
  rw [h,← sq,Real.sqrt_sq a.le,e,Complex.norm_real,Real.norm_of_nonneg a.le]

def Imposed (p : Setup l τ k) (ρ F : ℝ) (q : Mesh 1) (A : Channel q.sides M) :=
  ∀ C : ℝ, 0 < C → ∀ T : Field q.sides → ℂ, Continuous T → (∀ U, ‖T U‖ ≤ C) →
    layerPrice A p.r₀ (beta 1 q.a) k T ≤
      2 * (Real.exp (-(Forest.rejectionRate l ρ * F)) * (initLaw q k).reference * C)

lemma impose (r : Regime p m₀ ρ) (b : Suitable p m₀ ρ F M)
    (u : Real.log 2 ≤ Forest.rejectionRate l ρ * F)
    (t : Route p n F (initLaw q k) I J A₁)
    (f : (Forest.exterior M p.r₀).rare (initLaw q k) I (Forest.rejectionRate l ρ * F)) :
    Imposed p ρ F q A₁ := by
  intro C v T h d
  exact t.all_costs r b u f (inserted_int (beta 1 q.a) k h) v
    (fun U => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (d U) (norm_nonneg _))

theorem impose_zero {p : Setup l τ 0} (g : Imposed p ρ F q A₁)
    (v : 0 < C) (h : Continuous T₁) (d : ∀ U, ‖T₁ U‖ ≤ C) :
    layerPrice A₁ p.r₀ (beta 1 q.a) 0 T₁ / ‖num q 0‖ ≤
      2 * (Real.exp (-(Forest.rejectionRate l ρ * F)) * C) := by
  have z : 0 < ‖num q 0‖ := norm_pos_iff.mpr (grid_nz 0 q)
  refine (div_le_iff₀ z).mpr ((g C v T₁ h d).trans_eq ?_)
  rw [zero_reference]
  ring

end MarkFlow

end YMCS.Marked.Shell
end
