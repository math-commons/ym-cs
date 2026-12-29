import CloverShellFailRatePhase
/-! A marked perturbation of the input can be tested after many cut steps using the original two positive probabilities. -/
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

lemma rare_output {f : Comparison.Test M} (w : W.positive) (g : J.good)
    (a : f.rare W J D) :
    f.variation J ≤ Real.exp (-D) * W.reference := by
  have x := (event_pair f g).bound
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at x
  have v := (event_pair f g).right
  have y := (div_le_iff₀ w.1).mp a.1
  have z := (div_le_iff₀ w.2).mp a.2
  apply le_of_sq_le_sq _ (mul_pos (Real.exp_pos _) (Laws.reference_pos w)).le
  rw [mul_pow,Laws.reference,Real.sq_sqrt (mul_pos w.1 w.2).le,sq (Real.exp (-D)),mul_mul_mul_comm]
  exact x.trans (mul_le_mul y z v (mul_pos (Real.exp_pos _) w.1).le)

def perturb (W : Laws N) (h : Integrable T (prior N)) :=
  (⟨T,W.e,W.p,h,W.ie,W.ip⟩ : Laws N)

lemma perturb_good (g : W.good) (h : Integrable T (prior N)) (q : ∀ U, ‖T U‖ ≤ ‖W.a U‖) :
    (perturb W h).good := fun U => Pair.make (g U).left (g U).right
      ((pow_le_pow_left₀ (norm_nonneg _) (q U) 2).trans (g U).bound)

lemma after_cut {f : Comparison.Test M} (w : W.positive) (g : W.good)
    (b : Fits A W I false) (h : Integrable T (prior N)) (q : ∀ U, ‖T U‖ ≤ ‖W.a U‖)
    (a : f.rare W I D) :
    eventCost f (A.send T) ≤ Real.exp (-D) * W.reference := by
  obtain ⟨X,Y,r,⟨_,e,p⟩,k,_⟩ := A.evolve (perturb W h)
  have d : f.rare (perturb W h) X D := by
    rw [Comparison.Test.rare,Comparison.Test.pure,Comparison.Test.doubled,← e,← p]
    change (∫ U, Channel.carry W.e false A U * f.w U ∂prior M) / W.zE ≤ _ ∧
      (∫ U, Channel.carry W.p false A U * f.w U ∂prior M) / W.zP ≤ _
    rw [b.2.1,b.2.2]
    exact a
  obtain ⟨y,s⟩ := r.pairs (perturb_good g h q)
  have j := rare_output (W:=perturb W h) w y (f.dominate w s d)
  change A.send T = Y.a at k
  rw [k]
  exact j
end MarkFlow

end YMCS.Marked.Shell
end
