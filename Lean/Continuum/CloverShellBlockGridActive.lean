import CloverShellBlockGridRemainder
/-! Each eligible signed reading admits an actual chain of kernels with nonvanishing denominator throughout its terminal chart. -/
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

structure Active (p : Setup l τ k) (A : Channel N M) (β : ℝ) (J : Laws M) : Prop where
  carried : A.send (density β k) = J.a
  origin : J.a 1 ≠ 0
  live : ∀ U ∈ Laws.flatSet M p.r₀, J.a U ≠ 0

theorem read_active (s : SectionOn p M) (r : ReadAt p γ D M F n J)
    (a : Anchor p J (anchoredLog p J)) :
    ∃ A : Channel (inputGrid l n M) M, Active p A (F*l.val^n) J := by
  obtain ⟨_,b⟩ := read_run r
  obtain ⟨A,_,x,_⟩ := fits_run b
  refine ⟨A,x,a.2.2.1,fun U h => ?_⟩
  obtain ⟨u,g,e⟩ := s.has h
  have d := r.inside (show Forest.flat p.r₀ U from h) e
  rw [reducedAt,Set.indicator_of_mem h,a.2.2.2 u,mul_div_cancel_left₀ _ a.2.2.1] at d
  intro f
  rw [f,zero_div] at d
  exact Complex.exp_ne_zero _ d.symm

def conditional (A : Channel N M) (β : ℝ) (k : ℤ) (T : Field N → ℂ) (V : Field M) :=
  A.send (fun U => density β k U * T U) V / A.send (density β k) V

lemma Active.capture_eq (a : Active p A β J) :
    capture A p.r₀ (density β k) = (J.inner p.r₀).trace := by
  rw [capture,a.carried,Laws.inner_trace]
end MarkFlow

end YMCS.Marked.Shell
end
