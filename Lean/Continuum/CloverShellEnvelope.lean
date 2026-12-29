import CloverShellPlaquette
/-! A fixed bounded continuous weight vanishing on flat clover leaves controls all six labels simultaneously. -/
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
variable {G μ : Fin n → Tiles 1 → ℂ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)

def envelope (W : Tiles 1) :=
  min 1 (2 * ∑ i : Axis, plaquettes (blades (model 0 W) 0 i))

lemma envelope_cont : Continuous envelope := by
  have t : Continuous (model (0 : Fin 1)) :=
    (paste_cont unitTile).comp ((restrict_cont 0).prodMk continuous_const)
  have a (i : Axis) (s : Corners) :
      Continuous (fun W : Tiles 1 => blades (model 0 W) 0 i s) :=
    (leaf_continuous _ _ _ _ _).comp t
  have h (i : Axis) : Continuous (fun W : Tiles 1 => plaquettes (blades (model 0 W) 0 i)) :=
    (continuous_finsetSum _ fun s _ =>
      (show Continuous loss from continuous_const.sub continuous_half).comp (a i s)).div_const _
  exact continuous_const.min (continuous_const.mul (continuous_finsetSum _ fun i _ => h i))

lemma envelope_nn (W : Tiles 1) : 0 ≤ envelope W :=
  le_min zero_le_one (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => plaq_nn _))

theorem probe_envelope (p : Label) (W : Tiles 1) : ‖probe p W‖ ≤ envelope W := by
  refine le_min (probe_le p W) ?_
  rw [probe,feature,component_eq,Complex.ofReal_one,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have q := plaq_le (blades (model 0 W) 0)
  rw [two_mul]
  exact (average_le _ _).trans (add_le_add (q _) (q _))

def envelopeN (W : Tiles n) := ∏ i, envelope (restrictOne i W)

lemma envelopeN_cont (n : ℕ) : Continuous (envelopeN (n:=n)) :=
  continuous_finsetProd _ fun i _ => envelope_cont.comp (restrict_cont i)

theorem tensor_envelope (p : Fin n → Label) (W : Tiles n) :
    ‖tensor p W‖ ≤ envelopeN W := by
  rw [tensor,test,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => probe_envelope _ _)

end YMCS.Marked.Shell
end
