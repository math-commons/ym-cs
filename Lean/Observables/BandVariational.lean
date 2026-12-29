import BandMinMax

/-!
# A test of the leading width via orthonormal trial states
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
open scoped InnerProductSpace ComplexConjugate
variable {H : Strip.Cutoff.Panel} {m r : ℕ} {c : ℝ}
  {v : Fin d → V H}

def Upper (H : Strip.Cutoff.Panel) (m : ℕ) (K : ℝ) :=
  ∀ x : V H, ray H m x ≤ K * ‖x‖^2

lemma Upper.bound (v : Upper H m K) (j : 0 < m) (k : 0 ≤ K) :
    Strip.Cutoff.raw H 0 ^ m ≤ K := by
  by_cases card : 0 < Fintype.card H.J
  · let i := listing H ⟨0,card⟩
    have h := v (frame H i)
    rw [ray,tick_eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,
        (frame H).orthonormal.norm_eq_one,one_pow,mul_one] at h
    simp only [Strip.Cutoff.raw,pad,dif_pos card]
    simpa only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_one,one_pow,mul_one,Complex.ofReal_re,i] using h
  simpa only [Strip.Cutoff.raw,pad,dif_neg card,zero_pow j.ne'] using k

def Trial (H : Strip.Cutoff.Panel) (δ : ℝ) (d : ℕ) (e : ℝ) :=
  ∃ m : ℕ, ∃ K : ℝ, ∃ v : Fin d → V H,
    0 < m ∧ 0 ≤ K ∧ Upper H m K ∧ Orthonormal ℂ v ∧
    K ≤ (1+e)^(δ*(m:ℝ)) * (K - ∑ k, (K - ray H m (v k)))

lemma of_raw (p : 0 < δ) (h : 0 ≤ e) (j : 0 < m)
    (a : Strip.Cutoff.raw H 0 ^ m ≤ (1+e)^(δ*(m:ℝ)) * Strip.Cutoff.raw H r ^ m)
    (c : ℝ) : weights H c δ 0 ≤ (1+e)*weights H c δ r := by
  have q : 0 ≤ 1+e := by positivity
  apply (rpow_le_rpow_iff (weights_nn ..) (mul_nonneg q (weights_nn ..))
    (show (0:ℝ) < δ*m by positivity)).mp
  have w := power_tick p H c m
  unfold Strip.Cutoff.power at w
  rw [Real.mul_rpow q (weights_nn ..),w,w,mul_left_comm]
  exact mul_le_mul_of_nonneg_left a (exp_pos _).le

theorem Trial.bound (v : Trial H δ d e) (p : 0 < δ) (h : 0 ≤ e) (u : 0 < d)
    (c : ℝ) : weights H c δ 0 ≤ (1+e)*weights H c δ (d-1) := by
  obtain ⟨m,K,w,j,k,l,o,a⟩ := v
  have r := l.bound j k
  exact of_raw p h j (r.trans (a.trans (mul_le_mul_of_nonneg_left (ray_lower o u m r)
    (by positivity)))) c

lemma thin_of_trials (T : Tower β w g k R x y) (p : ∀ i, 0 < β i) (r : 0 < R)
    (u : 0 < d) (h : 0 ≤ e) (v : ∃ᶠ i in atTop, Trial (T.panel i) (β i/R) d e) :
    Thin β w g k R x y d e :=
  ⟨T,v.mono fun i a => a.bound (div_pos (p i) r) h u _⟩

#print axioms Upper.bound
#print axioms of_raw
#print axioms Trial.bound
#print axioms thin_of_trials

end YMCS.Five.Exterior.Slab.Band
