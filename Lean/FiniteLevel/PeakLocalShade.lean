import PeakLocalSlope
/-!
# A mean of separated radial ramps
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}

def geo (R : ℝ) (k : ℕ) := (4:ℝ)^k*R

lemma geo_mono (hr : 0 < R) (a : k ≤ u) : geo R k ≤ geo R u :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) a) hr.le

lemma geo_le (hr : 0 < R) (k : ℕ) : R ≤ geo R k :=
  le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))

lemma geo_pos (hr : 0 < R) (k : ℕ) : 0 < geo R k := hr.trans_le (geo_le hr k)

lemma geo_gap (hr : 0 < R) (a : k < u) : 4*geo R k ≤ geo R u := by
  refine le_trans ?_ (geo_mono hr a)
  rw [geo,geo,pow_succ]
  exact le_of_eq (by ring)

def shade (ρ : Site M → ℝ) (R : ℝ) (N : ℕ) (x : Site M) :=
  (N:ℝ)⁻¹ * ∑ k ∈ range N, ramp (geo R k) (ρ x)

theorem shade_one (hr : 0 < R) (hn : 0 < N) (a : ρ x ≤ R) : shade ρ R N x = 1 := by
  have eq (k : ℕ) := ramp_one (geo_pos hr k) (a.trans (geo_le hr k))
  simp [shade,eq,hn.ne']

theorem shade_small (ρ : Site M → ℝ) (R : ℝ) (hn : 0 < N) (x : Site M) :
    |shade ρ R N x| ≤ 1 := by
  change ‖(N:ℝ)⁻¹ • ∑ k ∈ range N, ramp (geo R k) (ρ x)‖ ≤ _
  exact average hn _ fun k _ => ramp_small _ _

theorem shade_in (ρ : Site M → ℝ) (hr : 0 < R) (N : ℕ) :
    InBall (shade ρ R N) ρ (2*geo R N) := by
  intro x hx
  by_contra! h₁
  apply hx
  have e (k : ℕ) (hk : k ∈ range N) : ramp (geo R k) (ρ x) = 0 :=
    ramp_zero (geo_pos hr k) ((mul_le_mul_of_nonneg_left
      (geo_mono hr (mem_range.mp hk).le) (by norm_num)).trans h₁.le)
  rw [shade,sum_eq_zero e,mul_zero]

#print axioms shade_one
#print axioms shade_small
#print axioms shade_in

end YMCS.Peak.Lattice
