import StripRatio
/-!
# Taking the physical limit with one fixed cut fraction
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
open FiveBox FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
open Physical
variable {C D c δ : ℝ}
open Torus.ObservationGrid
variable {ι : Type} {lmt : Filter ι} {W M : ι → Shape} {b₀ : ι → ℝ} {L H K : Period}
variable {a₀ a₁ u v : ι → ℕ} {x : ℝ}

lemma half_span (e : Family lmt (board a₀ a₁ u u) b₀ L) :
    Tendsto (fun i => 4 / b₀ i * ((u i:ℝ)+1)) lmt (𝓝 (L 2/2)) := by
  refine ((e.spans 2).div_const 2).congr' (Eventually.of_forall fun i => ?_)
  simp only [board,LengthChange.count,Nat.cast_add,Nat.cast_one]
  ring

lemma half_grows (e : Family lmt (board a₀ a₁ u u) b₀ L) :
    Tendsto (fun i => (u i:ℝ)+1) lmt atTop := by
  refine ((Seam.period_limit e 2).const_mul_atTop (by norm_num : (0:ℝ)<1/2)).congr'
    (Eventually.of_forall fun i => ?_)
  simp only [board,LengthChange.count,Nat.cast_add,Nat.cast_one]
  ring

lemma sparse (e : Family lmt (board a₀ a₁ u u) b₀ L)
    (d : Family lmt (board a₀ a₁ u v) b₀ H) (m : ℕ) (h : m * (L 2/2) * C < H 2 * δ) :
    ∀ᶠ i in lmt, (m:ℝ)*((u i:ℝ)+1)*C < ((board a₀ a₁ u v i 2).val:ℝ)*δ := by
  have z := (((half_span e).const_mul (m:ℝ)).mul_const C).eventually_lt
    ((d.spans 2).mul_const δ) h
  filter_upwards [e.good,z] with i q y
  apply (mul_lt_mul_iff_right₀ (div_pos (by norm_num : (0:ℝ)<4) q.2.pos)).mp
  linarith only [y]

theorem approach (l m : ℕ) (e : Family lmt (board a₀ a₁ u u) b₀ L)
    (d : Family lmt (board a₀ a₁ u v) b₀ H) (f : Family lmt (board a₀ a₁ v v) b₀ K)
    (p : Prices 1 D) (a : 0 < δ) (h : m * (L 2/2) * cap D l < H 2 * δ) :
    ∀ᶠ i in lmt, Good (board a₀ a₁ u v i) (b₀ i) l m δ := by
  obtain ⟨C,c,w⟩ := weight_bound l e d f
  have o := ((d.mean_difference e l).const_mul 2).abs
  rw [mul_zero,abs_zero] at o
  have z : 0 < target δ C := by unfold target; positivity
  have g := ((half_grows e).atTop_mul_const (half_pos z)).eventually
    (eventually_gt_atTop (4*(target δ C+720*Real.exp (Mirror.fee l D)^2)))
  filter_upwards [e.prepaid,d.prepaid,f.parity,w,o.eventually_lt_const (half_pos a),
    (Seam.variance_limit e l).eventually_lt_const (by positivity : 0 < target δ C/8),g,
    sparse e d m h] with i q y b v₁ v₂ v₃ v₄ v₅
  exact criterion q p l m y b a c v₁ v₂.le v₃.le v₄ v₅

#print axioms half_span
#print axioms half_grows
#print axioms sparse
#print axioms approach

end YMCS.Marked.FiniteLevel.Flow.Strips
