import CloverShellFailRateChoose
/-! The retained signed scalar and the full trace are comparable. Keep also the mass bound needed for relative comparisons. -/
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
open YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ}

structure Proportional (p : Setup l τ k) (J : Laws M) (Z₀ : ℂ) (C : ℝ) : Prop where
  lower : ‖Z₀‖ / 2 ≤ ‖(J.inner p.r₀).trace‖
  upper : ‖(J.inner p.r₀).trace‖ ≤ 2 * ‖Z₀‖
  total : J.mass ≤ C * ‖Z₀‖

lemma proportional_of_cost {d : ℝ} (q : 0 < F) (g : 5 ≤ d/32*F)
    (tr : I.trace = Z (inputGrid l n M) (F*l.val^n) k)
    (e : relativeMass l k M F n (I.sub J).mass ≤ Real.exp (-(d/8*F)))
    (c : relativeMass l k M F n J.mass ≤ Real.exp (d/16*F))
    (o : relativeMass l k M F n ((Forest.exterior M p.r₀).variation J) ≤ Real.exp (-(d/8*F))) :
    Proportional p J (Z (inputGrid l n M) (F*l.val^n) k) (Real.exp (d/16*F)) := by
  have u : 0 < ‖I.trace‖ := by rw [tr]; exact source_pos l k M q n
  have t : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖I.trace‖ := by
    rw [tr]
    exact (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
  rw [relativeMass,t] at e c o
  have y : Real.exp (-(d/8*F)) ≤ 1/4 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith only [Real.add_one_le_exp (d/8*F),g]
  have b := (I.diff_trace (J.inner p.r₀)).trans (I.inner_diff J _)
  have v := (div_le_iff₀ u).mp (e.trans y)
  have z := (div_le_iff₀ u).mp (o.trans y)
  rw [← tr]
  refine ⟨?_,?_,(div_le_iff₀ u).mp c⟩
  · linarith only [norm_sub_norm_le I.trace (J.inner p.r₀).trace,v,z,b]
  have a := norm_sub_norm_le (J.inner p.r₀).trace I.trace
  rw [norm_sub_rev] at a
  linarith only [a,b,v,z,u]

end MarkFlow

end YMCS.Marked.Shell
end
