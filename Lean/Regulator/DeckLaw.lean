import DeckChange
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

open YMCS.HighForm

variable (a : Double M N) (p : Slice.Free l N ≃ Slice.Free l M × Bool)
    (hp : ∀ i, (p i).1 = a.slot i)
    {D₀ : Field (fine l N) → ℝ} {Z : Field (fine l N)}
    (P : Form (Slice.bare l N τ D₀ V Z))
    (Q : Form (Slice.bare l N τ D₀ (a.roll V) ((a.finer l).roll Z)))
    (same : ∀ᶠ U in 𝓝 Z, D₀ ((a.finer l).roll U) = D₀ U)


include hp in
lemma Double.exchange_factors (s : ℝ) (z : Modes l N) (f : Slice.Free l N → ℝ) :
    localFactors s ((a.finer l).roll Z) (a.roll V) (z ∘ flip p) (f ∘ flip p) =
      localFactors s Z V z f := by
  unfold localFactors
  rw [a.roll_displace p hp,a.roll_kernel]
  exact congrArg₂ (· * ·) (congrArg (_ * ·) ((a.freeTurn p hp).prod_comp
    (fun i => Angular.weight (z i)))) ((a.freeTurn p hp).prod_comp f)

include hp same in
theorem Double.exchange_physical (G : Field (fine l N) → ℝ) (t R : ℝ) (x : Modes l N)
    (h : G ((a.finer l).roll (Comparison.displaced P t x)) = G (Comparison.displaced P t x)) :
    physicalPacket Q G t R (x ∘ flip p) = physicalPacket P G t R x := by
  unfold physicalPacket packet stationaryFactor
  rw [a.exchange_det p hp P Q same,a.exchange_offset p hp P Q same,
    show (exchange p (Slice.offset P t x)).ofLp = (Slice.offset P t x).ofLp ∘ flip p from rfl,
    a.roll_displace p hp]
  unfold Comparison.displaced at h
  rw [h]
  exact congrArg (_ * ·) (a.exchange_factors p hp (heat τ t)
    (Slice.offset P t x).ofLp (cancelGaussian x))

lemma rename_triples {I : Type} [Fintype I] (w : 0 < R) (f : (I → Colour.Triple) → ℝ)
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
theorem Double.exchange_window (G : Field (fine l N) → ℝ)
    {W : Comparison.Window l N} (u : Identifies W P t R) (v : Identifies W Q t R)
    (ht : 0 < t) (w : 0 < R) (adm : Admitted (fun U => (G U:ℂ)))
    (sym : ∀ x ∈ Gibbs.box (Slice.Free l N) R,
      G ((a.finer l).roll (Comparison.displaced P t x)) = G (Comparison.displaced P t x)) :
    W.cut.applyK (heat τ t) G (a.roll V) = W.cut.applyK (heat τ t) G V := by
  obtain ⟨p,hp⟩ := a.modes l
  rw [actual_integral Q G v ht w adm,actual_integral P G u ht w adm,
    ← rename_triples w (physicalPacket Q G t R) (a.freeTurn p hp)]
  refine integral_congr_ae ?_
  filter_upwards [(Gibbs.cube (I := Slice.Free l N)
      (volume : Measure Colour.Triple) w).full] with z hz
  exact a.exchange_physical p hp P Q same G t R z (sym z hz)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
