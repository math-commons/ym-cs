import DoublePacket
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

open Slice.Continuation
variable {A₀ : Field (fine l M) → ℝ} {U₀ : Field (fine l M)} {V₀ : Field M}
    (P : Form (Slice.bare l M τ A₀ V₀ U₀))
    (F₀ : Field (fine l M) → ℝ)

variable {L : Type} {n b : ℝ} {A : Conditioning.Cover (Slice.Free l M) L n}

lemma packet_nn (p : 0 < t) (d : 0 < R) (f : ∀ Z, 0 ≤ F₀ Z) (x : Modes l M) :
    0 ≤ physicalPacket P F₀ t R x :=
  mul_nonneg (mul_nonneg (stationary_pos P volume p d).le (f _)) (factors_nn P t x)

theorem packet_density (p : 0 < t) (d : 0 < R) (f : ∀ Z, 0 ≤ F₀ Z)
    (w : Gibbs.Density A b R (fun X => ‖ratioWeight P (fun Z => (F₀ Z:ℂ)) t X‖)) :
    Gibbs.Density A b R (physicalPacket P F₀ t R) := by
  have y := common_pos P volume p d
  obtain ⟨g,K,h,u,z,hz,e⟩ := w
  refine ⟨g,K,h,u,_,mul_pos y hz,?_⟩
  intro x hx
  have u := congrArg norm (actual_packet P F₀ t R x)
  have b₁ := e x hx
  change ‖ratioWeight P (fun Z => (F₀ Z:ℂ)) t x‖ = z * exp (g x) at b₁
  rw [Complex.norm_real,Real.norm_of_nonneg (packet_nn P F₀ p d f x),norm_mul,
    Complex.norm_real,Real.norm_of_nonneg y.le,b₁,← mul_assoc] at u
  exact u

lemma on_product {g : Modes l M → ℝ} (w : Gibbs.Density A b R g) (r : 1 ≤ R) :
    Integrable g (Conditioned.product volume R) ∧
    0 < (∫ x, g x ∂Conditioned.product volume R) := by
  obtain ⟨_,_,h,_,_,p,e⟩ := w
  obtain ⟨i,j,_⟩ := Gibbs.log_value volume (zero_lt_one.trans_le r) (h R r le_rfl).cont p e
  exact ⟨i,j⟩

lemma packet_parts (p : 0 < t) (d : 0 < R) (f : ∀ Z, 0 ≤ F₀ Z)
    {x : Modes l M} (g : 0 < physicalPacket P F₀ t R x) :
    0 < F₀ (Comparison.displaced P t x) ∧
    0 < localFactors (heat τ t) U₀ V₀ (Slice.offset P t x).ofLp (cancelGaussian x) := by
  unfold physicalPacket packet at g
  have y := stationary_pos P volume p d
  exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_left g (factors_nn P t x)) y.le,
    pos_of_mul_pos_right g (mul_nonneg y.le (f _))⟩

end Repeated

end
end YMCS.Torus.Vacuum.Forest
