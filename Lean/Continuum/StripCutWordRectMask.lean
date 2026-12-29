import StripCutWordRectWalk
/-! A bounded gauge-invariant function of exactly the four sides of a spatial rectangle. -/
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
namespace Rectangle
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped Classical
variable {N : Shape} {A B : ℕ} {g : ℝ} {k : ℤ}

def loop (X : Links N) (x : Base N) (m n : ℕ) :=
  (walk X 0 x m * walk X 1 (advance 0 m x) n) *
    (walk X 1 x n * walk X 0 (advance 1 n x) m)⁻¹

lemma loop_gauge (X : Links N) (x : Base N) (m n : ℕ) (G : Line N) :
    loop (Bridge.rotate src dst G X) x m n =
      G x * loop X x m n * (G x)⁻¹ := by
  simp [loop,walk_gauge,advance_comm,mul_assoc]

lemma loop_cont (x : Base N) (m n : ℕ) :
    Continuous (fun X => loop X x m n) :=
  ((walk_cont _ _ _).mul (walk_cont _ _ _)).mul
    ((walk_cont _ _ _).mul (walk_cont _ _ _)).inv

def mask (x : Base N) (m n : ℕ) : Mask (Links N) where
  f X := shiftCost (loop X x m n) / 2
  meas := by
    have h := Complex.continuous_re.comp (loop_cont x m n).subtype_val.matrix_trace
    exact ((continuous_const.add (h.div_const _)).div_const _).measurable
  pos X := div_nonneg (shift_bounds _).1 (by norm_num)
  hi X := (div_le_one (by norm_num : (0:ℝ)<2)).mpr (shift_bounds _).2

theorem invariant (X : Links N) (x : Base N) (m n : ℕ) (G : Line N) :
    (mask x m n).f (Bridge.rotate src dst G X) = (mask x m n).f X := by
  simp only [mask,loop_gauge,shiftCost,su_cyclic (G x * _) (G x)⁻¹,inv_mul_cancel_left]

theorem perimeter {X Y : Links N} (x : Base N) (m n : ℕ)
    (a : ∀ i < m, X (advance 0 i x,0) = Y (advance 0 i x,0))
    (b : ∀ i < n, X (advance 1 i (advance 0 m x),1) = Y (advance 1 i (advance 0 m x),1))
    (c : ∀ i < n, X (advance 1 i x,1) = Y (advance 1 i x,1))
    (d : ∀ i < m, X (advance 0 i (advance 1 n x),0) = Y (advance 0 i (advance 1 n x),0)) :
    (mask x m n).f X = (mask x m n).f Y := by
  simp only [mask,loop,walk_local _ _ _ a,walk_local _ _ _ b,walk_local _ _ _ c,walk_local _ _ _ d]

end Rectangle

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
