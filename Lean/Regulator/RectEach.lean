import RectExact
import RectCopies
import TiltEach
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
open YMCS.HighForm Slice.Continuation YMCS.SignedCover.TiltDisk
variable (a : Rect M N)
  {A₀ : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
  {U₀ : Field (fine l M)} {V₀ : Field M}
  (P : Form (Slice.bare l M τ A₀ V₀ U₀))
  (Q : Form (Slice.bare l N τ D₀ (a.copy V₀) ((a.finer l).copy U₀)))

variable {b r₁ ξ₀ : ℝ} {f₀ : Field (fine l M) → ℂ} {g₀ : Field (fine l N) → ℂ}
    {ξ : ℂ} {W₀ : Comparison.Window l M} {W₁ : Comparison.Window l N}
    {cost : ℝ}

open YMCS.Gibbs
theorem Rect.each {h₀' h₁' : ℂ}
    (q : ∀ x, Q.op (a.diagonalMap l x) = a.diagonalMap l (P.op x))
    (eq : ∀ w : Translation a, ∀ x, Q.op (w.permute l x) = w.permute l (Q.op x))
    (p : 0 < t) (r : 0 < R) (h : Tall m M) (hb : 0 ≤ b)
    (h₀ : Admitted f₀) (h₁ : Admitted g₀)
    (s₀ : Identifies W₀ P t R) (s₁ : Identifies W₁ Q t R)
    (u₀ : Selected volume (selfCover l M) b R (signedPacket P f₀ t R) h₀')
    (u₁ : Selected volume (a.geometry l h) b R (signedPacket Q g₀ t R) h₁')
    (z : ∀ w : Translation a, ∀ x ∈ box (Free l N) R,
      g₀ ((w.finer l).roll (Comparison.displaced Q t x)) = g₀ (Comparison.displaced Q t x))
    (v : PerSite b m R r₁ (count N) a.degree
      (Fintype.card (Free l N)) (Fintype.card (Free l M)))
    (logdet : |a.degree*log (LinearMap.det P.op) - log (LinearMap.det Q.op)| ≤ ε)
    (rate : ε/2 + cost ≤ count N*Real.exp (-(8*r₁)))
    {W : ↥(box (E := Colour.Triple) (Free l M) R) → ℂ} (cw : Continuous W) (bw : ∀ x, ‖W x‖ ≤ cost)
    (old : ∀ x : ↥(box (E := Colour.Triple) (Free l M) R), (f₀ (Comparison.displaced P t x))^a.degree =
      g₀ ((a.finer l).copy (Comparison.displaced P t x))*ξ*Complex.exp (W x)) :
    let D := ((-(a.degree*log (LinearMap.det P.op) - log (LinearMap.det Q.op))/2:ℝ):ℂ)
    let y := (D + W ⟨0,origin _ r.le⟩) + ((a.degree:ℂ)*h₀' - h₁')
    ‖y‖ ≤ count N*Real.exp (-r₁) ∧
      (W₀.cut.applyK (heat τ t) f₀ V₀)^a.degree =
        W₁.cut.applyK (heat τ t) g₀ (a.copy V₀)*ξ*Complex.exp y := by
  rw [signed_integral _ _ s₀ p r h₀,signed_integral _ _ s₁ p r h₁]
  let D := ((-(a.degree*log (LinearMap.det P.op) - log (LinearMap.det Q.op))/2:ℝ):ℂ)
  refine each_step u₁ u₀ r hb triple_dim (fun _ => dist_self _)
    (a.degree_on_modes l) (a.copies _ (fun g x hx =>
      Translation.packet a Q g g₀ (eq g) x (z g x hx))) v
    (W := fun x => D + W x) (continuous_const.add cw) ?_ ?_
  · have hD : ‖D‖ ≤ ε/2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,
        abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      exact div_le_div_of_nonneg_right logdet (by norm_num)
    exact fun x => (norm_add_le ..).trans ((add_le_add hD (bw x)).trans rate)
  intro x
  exact a.packet_eq P Q q p r x.val (old x)

end Repeated

end
end YMCS.Torus.Vacuum.Forest
