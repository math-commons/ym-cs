import TileScale
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

def mismatch (U : Field M) (F : Field (fine k M)) : Field M :=
  U * (Vacuum.predict k M F)⁻¹

def inc (V : Field M) (i c : Axis) :=
  curl (i+1) (i+2) (comp V (i+1) c) (comp V (i+2) c)

def residual (U : Field M) (F : Field (fine k M)) (i c : Axis) :=
  comp (faces U) i c -
    tile (actual k M) (i+1) (i+2) (comp (faces F) i c) - inc (mismatch U F) i c

/-- The required *one stencil* error bound, in Wilson energy.
δ will be a constant times the radius at this step. -/
def ErrorAt (U : Field M) (F : Field (fine k M)) (δ : ℝ) :=
  ∀ i c, L (residual U F i c) ≤ δ*(√(energy F)+√(links (mismatch U F)))

variable (B : Blur N M b) (U : Field M) (F : Field (fine k M))

theorem split_bound (i c : Axis) :
    L (tile B (i+1) (i+2) (comp (faces U) i c)) ≤
    L (tile (B.comp (actual k M)) (i+1) (i+2) (comp (faces F) i c)) +
    L (tile B (i+1) (i+2) (inc (mismatch U F) i c)) +
    L (tile B (i+1) (i+2) (residual U F i c)) := by
  have e : comp (faces U) i c =
      tile (actual k M) (i+1) (i+2) (comp (faces F) i c) +
      inc (mismatch U F) i c + residual U F i c := by
    unfold residual
    abel
  rw [e,map_add,map_add,tile_comp]
  exact (triangle _ _).trans (add_le_add (triangle _ _) le_rfl)

lemma sqrt_major (x : ℝ) : x ≤ (√x)^2 := by
  by_cases h : 0 ≤ x
  · exact (sq_sqrt h).symm.le
  · exact le_trans (le_of_not_ge h) (sq_nonneg _)

theorem curl_paid (V : Field M) (i c : Axis) (h : 0 ≤ H)
    (g : 2*links V ≤ H^2*A) :
    √b*L (tile B (i+1) (i+2) (inc V i c)) ≤ 4*H*√A := by
  have w (j : Axis) : L (comp V j c) ≤ H*√A := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact ((comp_sq _ _ _).trans g).trans (mul_le_mul_of_nonneg_left
      (sqrt_major A) (sq_nonneg _))
  refine (tile_curl B (i+1) (i+2) (comp V (i+1) c) (comp V (i+2) c)).trans ?_
  linarith only [w (i+1),w (i+2)]

theorem ErrorAt.paid (z : ErrorAt U F δ) (i c : Axis) (h : 0 ≤ H)
    (m : 0 ≤ δ) (e : √(energy F) ≤ 30*H*√A)
    (g : 2*links (mismatch U F) ≤ H^2*A) :
    √b * L (tile B (i+1) (i+2) (residual U F i c)) ≤ b*δ*32*H*√A := by
  have w : √(links (mismatch U F)) ≤ H*√A := by
    apply sqrt_le_iff.mpr
    rw [mul_pow]
    exact ⟨by positivity,le_trans (by linarith only [g,links_nn (mismatch U F)])
      (mul_le_mul_of_nonneg_left (sqrt_major A) (sq_nonneg _))⟩
  refine (mul_le_mul_of_nonneg_left (tile_bound _ _ _ _) (sqrt_nonneg _)).trans ?_
  rw [← mul_assoc,mul_self_sqrt (Nat.cast_nonneg b)]
  refine (mul_le_mul_of_nonneg_left (z i c) (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc _ (32:ℝ),mul_assoc _ (32*H),mul_assoc (b:ℝ) δ]
  gcongr
  linarith only [e,w,mul_nonneg h (sqrt_nonneg A)]

end
end YMCS.Torus.Squares
