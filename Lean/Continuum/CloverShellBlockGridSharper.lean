import CloverShellBlockGridAccumulate
import CloverShellBlockGridTiltedEvent
/-! The total variation at first failure is always no larger than the two global companion losses combined. -/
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
variable {f : Comparison.Test M} {S : Field M → ℂ} {V : Field M → ℝ}

theorem layer_square (A : Channel N M) (h : W.good) (t : ℝ) :
    (layerCost A t W.a)^2 ≤ rejected A t W.e * rejected A t W.p := by
  obtain ⟨_,Y,r,_,z,e,p⟩ := A.evolve W
  have v := event_pair (Forest.exterior M t) (r.pairs h).1
  rw [Comparison.Test.pure,Comparison.Test.doubled,final_value t Y.ie,
    final_value t Y.ip,← z,← e,← p] at v
  have i := ((A.fail_pair h).add v).bound
  rw [← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs] at i
  simp only [spent,sub_add_sub_cancel] at i
  exact i

def layerPrice (A : Channel N M) (t β : ℝ) (k : ℤ) (T : Field N → ℂ) :=
  layerCost A t (fun U => density β k U * T U)

theorem layer_sharper (A : Channel N M) (t β : ℝ) (k : ℤ) (h : Continuous T) :
    layerPrice A t β k T ≤ omitCost A t β k T := by
  have b := tilted_good β k h h.norm h.norm (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun U => (sq ‖T U‖).le)
  exact Real.le_sqrt_of_sq_le (layer_square A b t)
end MarkFlow

end YMCS.Marked.Shell
end
