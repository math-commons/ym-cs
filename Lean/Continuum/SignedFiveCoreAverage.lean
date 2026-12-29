import SignedFiveCoreBill
/-! The true signed contribution of the joint cutoff in the first kernel. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Real Torus.Vacuum.Slice
variable {K : ℝ}

lemma joint_average_fee {s C : ℝ} (p : 0 ≤ s) (g : 0 ≤ K) (c₀ : 0 ≤ C)
    (e : K*noiseCost M s ρ ≤ 1) (D : Cut o M)
    {J : Field (Cells.fine o M) → ℂ} (a : Measurable J) (b : ∀ U, ‖J U‖ ≤ 1)
    (r₀ : ∀ W, ‖heldRead β k D.reject J W‖ ≤ C*premium K s ρ W) :
    ‖cutLoss β k D p J‖ ≤ C * exp 1 := by
  rw [cut_formula _ _ D p a b]
  have u := mul_le_mul_of_nonneg_left (paid_limit o M g e) c₀
  rw [← integral_const_mul] at u
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ u)
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((paid_int _ _ _ _ _).const_mul _) (.of_forall fun V => ?_)
  change ‖(weightAt o s V:ℂ) * heldRead β k D.reject J (noise o V)‖ ≤ C * paidNoise o K s ρ V
  rw [paidNoise,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_nn _ _ _),
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (r₀ _) (weight_nn _ _ _)

lemma Sound.core_average (r₀ : Sound k q o (quietPower (patchWidth o) n j) M)
    (a : q.a ≤ 1) {s : ℝ} (p : 0 ≤ s)
    (e : linkFee q (patchWidth o) n j * noiseCost M s (noiseLevel o q) ≤ 1)
    (E : Finset (Site (Cells.fine o M)))
    (u : Site (Cells.fine o M) → Probe)
    (c₀ : E.card ≤ n) (b : ∀ i ∈ E, block (spanFine o) 2 (u i)) :
    ‖cutLoss (beta 1 q.a) k (coreCut o M (cooling o q)) p (inserted E u)‖ ≤ 4*q.a^(j+1)*exp 1 :=
  joint_average_fee p (linkFee_pos _ _ _ _).le (by have := q.pos; positivity) e _
    (Complex.continuous_ofReal.measurable.comp (prod_meas E u)) (inserted_small E u)
    (fun W => r₀.core_bill a p W E u c₀ b)

end YMCS.Marked.Shell.LocalPhase
end
