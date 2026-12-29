import SignedFivePremium
/-! Compute the moment exactly by the independent Haar coordinates of the noise, before prediction. -/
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

def increment (K s ρ : ℝ) := K * (normal (s/2)/normal s * exp (-(s/2*ρ)))

def tiltLink (K s ρ : ℝ) (x : SU) :=
  Slice.factor s x + K * (Slice.factor (s/2) x * exp (-(s/2*ρ)))

lemma tilt_link (K s ρ : ℝ) (W : Field M) (e : Site M × Axis) :
    Slice.factor s (W e) * extraFee K s ρ e W = tiltLink K s ρ (W e) := by
  have a : Slice.factor s (W e) * Forest.score s e W = Slice.factor (s/2) (W e) := by
    rw [Slice.factor,Forest.score,Slice.factor,← exp_add]
    congr 1
    ring
  rw [extraFee,tiltLink,← a]
  ring

lemma tilt_integral (K s ρ : ℝ) :
    (∫ x, tiltLink K s ρ x ∂haar) = normal s * (1 + increment K s ρ) := by
  have i (r : ℝ) : Integrable (Slice.factor r) haar :=
    (cont_factor r).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show tiltLink K s ρ = fun x => Slice.factor s x +
      K * (Slice.factor (s/2) x * exp (-(s/2*ρ))) from rfl,
    integral_add (i _) (((i _).mul_const _).const_mul _),integral_const_mul,integral_mul_const]
  change normal s + K * (normal (s/2) * _) = _
  rw [increment]
  have y := Slice.normal_pos s
  field_simp

lemma premium_integral (K s ρ : ℝ) (M : Shape) :
    (∫ W : Field M, std s W * premium K s ρ W ∂prior M) =
      (normal s * (1+increment K s ρ)) ^ Fintype.card (Site M × Axis) := by
  have e (W : Field M) : std s W * premium K s ρ W = ∏ i, tiltLink K s ρ (W i) := by
    rw [std,premium,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => tilt_link _ _ _ _ _
  simp_rw [e]
  unfold prior
  rw [integral_fintype_prod_eq_prod (fun _ : Site M × Axis => tiltLink K s ρ)]
  simp only [tilt_integral,prod_const,card_univ]

end YMCS.Marked.Shell.LocalPhase
end
