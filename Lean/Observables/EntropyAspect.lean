import EntropyActive

/-!
# An explicit rank-one aspect for every rational or real factor between one and two
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}
variable {W₁ : Period → ℝ}
open InfiniteBox.Cylinder (Unsplit UniformSeparation crossSection grow_two Flat)
variable {sp : Five.Exterior.Spectrum (rect P)}

lemma entropy_pair (a : 0 < x) (b : x < 1) (p : 0 < H)
    (h : H * (x^2+(1-x)^2) ≤ 1) : log H ≤ binary x := by
  have c := sub_pos.mpr b
  have y := log_le_sub_one_of_pos (mul_pos p a)
  have z := log_le_sub_one_of_pos (mul_pos p c)
  rw [Real.log_mul p.ne' a.ne'] at y
  rw [Real.log_mul p.ne' c.ne'] at z
  unfold binary
  linarith only [mul_le_mul_of_nonneg_left y a.le,mul_le_mul_of_nonneg_left z c.le,h]

def splitShare (H : ℝ) := (1 + √((2-H)/H))/2

def timeRatio (H : ℝ) := max 1 (log 19 / log (splitShare H / (1-splitShare H)))

theorem explicit_aspect (p : 1 < H) (q : H < 2) (r : timeRatio H ≤ v) :
    Admissible v H := by
  have h := one_pos.trans p
  have z := div_pos (sub_pos.mpr q) h
  have m := Real.sqrt_pos.mpr z
  have b := Real.sq_sqrt z.le
  have a : 1/2 < splitShare H := by unfold splitShare;linarith
  have e : splitShare H < 1 := by
    have j : (2-H)/H < 1 := (div_lt_one h).mpr (by linarith)
    unfold splitShare
    nlinarith
  have w := log_pos ((one_lt_div (sub_pos.mpr e)).mpr (show 1-splitShare H < splitShare H by linarith))
  obtain ⟨u,f⟩ := max_le_iff.mp r
  refine ⟨p,_,cooling_log a e u ((div_le_iff₀ w).mp f),entropy_pair (by linarith) e h ?_⟩
  have i := (eq_div_iff h.ne').mp b
  unfold splitShare
  linarith only [i]

theorem below_two (k₀ : ℕ) (p : 1 < H) (q : H < 2) (r : timeRatio H ≤ v) :
    ThermalBound.Scalar k₀ 1 ↔ ∃ R, 0 < R ∧ ReadingAt k₀ R H v :=
  adjacent_rank k₀ (explicit_aspect p q r)

#print axioms entropy_pair
#print axioms explicit_aspect
#print axioms below_two

end YMCS.Marked.Stress.Time
