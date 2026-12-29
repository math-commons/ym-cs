import StripCutWordBandEventL2WilsonDispMoveRows
/-! Use a common independent third staple. The squared chord inequality makes the two row costs a bound for the pair, even when their indices are coupled. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

variable {μ₀ : Measure (Links N)} [IsFiniteMeasure μ₀] [Fintype I] [Nonempty I]

lemma average_bound [Nonempty J] {f g : J → ℝ} {b : ℝ} (h : ∀ j, b ≤ 2*(f j+g j)) :
    b ≤ 2*(mean f+mean g) := by
  have p : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have q := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib] at q
  rw [mean,mean,← add_div,← mul_div_assoc,le_div_iff₀ p,mul_comm b]
  exact q

theorem coupled {a b : I → Options r} (h : Function.Injective a) (k : Function.Injective b)
    (s : Fintype.card (Options r) ≤ 4*Fintype.card I) (e : Plane.Edge N) :
    ∃ i, (∫ X, deficit r e (a i) (b i) X ∂μ₀) ≤ 16 * ∫ X, cost r e X ∂μ₀ := by
  let f (i j : Options r) := ∫ X, deficit r e i j X ∂μ₀
  obtain ⟨i,q⟩ := two_rows (fun i => mean (f i))
    (fun i => mean_nonneg fun j => integral_nonneg (deficit_nn r e i j)) h k s
  refine ⟨i,?_⟩
  rw [average_integral]
  refine le_trans (b:=2*(mean (f (a i))+mean (f (b i)))) (average_bound fun j => ?_)
    (by change _ ≤ 16 * mean (fun i => mean (f i)); linarith only [q])
  unfold f
  rw [← integral_add (deficit_int _ _ _ _) (deficit_int _ _ _ _),← integral_const_mul]
  apply integral_mono (deficit_int _ _ _ _)
    (((deficit_int _ _ _ _).add (deficit_int _ _ _ _)).const_mul _)
  intro X
  have z := triangle (bank r X e (a i)) (bank r X e (b i)) (bank r X e j)
  simp only [dist2] at z
  simp only [Pi.add_apply,deficit]
  linarith only [z]

end Spatial

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
