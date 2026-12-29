import RectPacket
import RectTransport
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm Slice.Continuation

variable {a : Rect M N} (w : Translation a)
    {D₀ : Field (fine l N) → ℝ} {Z : Field (fine l N)}
    (P : Form (Slice.bare l N τ D₀ V Z))
    (Q : Form (Slice.bare l N τ D₀ (w.roll V) ((w.finer l).roll Z)))
    (same : ∀ᶠ U in 𝓝 Z, D₀ ((w.finer l).roll U) = D₀ U)


lemma Translation.exchange_factors (s : ℝ) (z : Modes l N) (f : Slice.Free l N → ℝ) :
    localFactors s ((w.finer l).roll Z) (w.roll V) (z ∘ w.alias l) (f ∘ w.alias l) =
      localFactors s Z V z f := by
  unfold localFactors
  rw [w.roll_displace,w.roll_kernel]
  exact congrArg₂ (· * ·) (congrArg (_ * ·) ((w.alias l).prod_comp
    (fun i => Angular.weight (z i)))) ((w.alias l).prod_comp f)

include same in
theorem Translation.exchange_signed (G : Field (fine l N) → ℂ) (t R : ℝ) (x : Modes l N)
    (h : G ((w.finer l).roll (Comparison.displaced P t x)) = G (Comparison.displaced P t x)) :
    signedPacket Q G t R (x ∘ w.alias l) = signedPacket P G t R x := by
  rw [signed_value,signed_value]
  unfold stationaryFactor Comparison.displaced
  unfold Comparison.displaced at h
  rw [w.exchange_det P Q same,w.exchange_offset P Q same,
    show (w.permute l (Slice.offset P t x)).ofLp = (Slice.offset P t x).ofLp ∘ w.alias l from rfl,
    w.roll_displace,h]
  rw [show cancelGaussian (x ∘ w.alias l) = cancelGaussian x ∘ w.alias l from rfl,
    w.exchange_factors]

lemma rename_complex {I : Type} [Fintype I] (w : 0 < R) (f : (I → Colour.Triple) → ℂ)
    (e : I ≃ I) :
    (∫ x, f (x ∘ e) ∂Conditioned.product volume R) =
      ∫ x, f x ∂Conditioned.product volume R := by
  haveI := Conditioned.prob (volume : Measure Colour.Triple) w
  have t := measurePreserving_piCongrLeft (α := fun _ : I => Colour.Triple)
    (fun _ => Conditioned.law volume R) e
  unfold Conditioned.product
  rw [← t.integral_comp' (fun x => f (x ∘ e))]
  refine integral_congr_ae (Eventually.of_forall fun x => congrArg f ?_)
  exact funext fun i => Equiv.piCongrLeft_apply_apply (fun _ => Colour.Triple) e x i

include same in
theorem Translation.exchange_window (G : Field (fine l N) → ℂ)
    {W : Comparison.Window l N} (u : Identifies W P t R) (v : Identifies W Q t R)
    (ht : 0 < t) (hp : 0 < R) (adm : Admitted G)
    (sym : ∀ x ∈ Gibbs.box (Slice.Free l N) R,
      G ((w.finer l).roll (Comparison.displaced P t x)) = G (Comparison.displaced P t x)) :
    W.cut.applyK (heat τ t) G (w.roll V) = W.cut.applyK (heat τ t) G V := by
  rw [signed_integral Q G v ht hp adm,signed_integral P G u ht hp adm,
    ← rename_complex hp (signedPacket Q G t R) (w.alias l)]
  refine integral_congr_ae ?_
  filter_upwards [(Gibbs.cube (I := Slice.Free l N)
      (volume : Measure Colour.Triple) hp).full] with z hz
  exact w.exchange_signed P Q same G t R z (sym z hz)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
