import CloverShellSwap
import CloverShellDifference
/-! Adjoint of centering one mark, expressed by an exact operation on the signed joint tile density. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}

def eraseLaw (i : Fin n) (P : Tiles n → ℂ) (W : Tiles n) :=
  ∫ V, P (put i W V) ∂white 1

def centerSlot (i : Fin n) (m : Tiles 1 → ℂ) (P : Tiles n → ℂ) (W : Tiles n) :=
  P W - m (restrictOne i W) * eraseLaw i P W

lemma erase_cont (i : Fin n) (h : Continuous P) :
    Continuous (eraseLaw i P) := by
  have a := continuous_parametric_integral_of_continuous (μ:=white 1)
    (f:=fun W V => P (put i W V)) (h.comp (put_cont i)) (isCompact_univ (X:=Tiles 1))
  rw [Measure.restrict_univ] at a
  exact a

lemma center_cont (i : Fin n) (b : Continuous M₁) (h : Continuous P) :
    Continuous (centerSlot i M₁ P) :=
  h.sub ((b.comp (restrict_cont i)).mul (erase_cont i h))

lemma exchange_integral (i : Fin n) (f : Tiles n → Tiles 1 → ℂ)
    (h : Continuous (Function.uncurry f)) :
    (∫ W, ∫ V, f W V ∂white 1 ∂white n) =
      ∫ W, ∫ V, f (put i W V) (restrictOne i W) ∂white 1 ∂white n := by
  let g := Function.uncurry f
  let μ := (white n).prod (white 1)
  have a : Integrable g μ := h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have b : Integrable (fun z => g (exchange i z)) μ := by
    have e : Continuous (exchange i) := (put_cont i).prodMk ((restrict_cont i).comp continuous_fst)
    exact (h.comp e).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_prod g a).symm.trans (Eq.trans ?_ (integral_prod _ b))
  change (∫ z, g z ∂μ) = ∫ z, g (exchange i z) ∂μ
  rw [← integral_map (exchange_law i).measurable.aemeasurable h.aestronglyMeasurable,
    (exchange_law i).map_eq]

lemma erase_test (i : Fin n) (b : Continuous M₁) (h : Continuous P) (d : Continuous Q) :
    (∫ W, M₁ (restrictOne i W) * eraseLaw i P W * Q W ∂white n) =
      ∫ W, P W * (∫ V, M₁ V * Q (put i W V) ∂white 1) ∂white n := by
  have e := exchange_integral i (fun W V => P W * (M₁ V * Q (put i W V)))
    ((h.comp continuous_fst).mul ((b.comp continuous_snd).mul (d.comp (put_cont i))))
  simp only [put_twice,integral_const_mul,integral_mul_const] at e
  simpa only [eraseLaw,mul_comm,mul_left_comm,mul_assoc] using e.symm

end YMCS.Marked.Shell
end
