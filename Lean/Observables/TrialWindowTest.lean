import GroundWindowBare

/-!
# One upper form, one trial vector and one uncalibrated trace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {W : Spectrum (Stress.rect Q)} {o : Mesh S}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {H H' : Strip.Cutoff.Panel} {c δ : ℝ}
variable {T : Tower (spacing L) w₀ g k L 1 1} {U : Tower (spacing L) w₀ g k L 3 3}

def rating (K x y z : ℝ) :=
  log x + (coefficient K-1)*log y - coefficient K/9*log z

def trial (K : ℝ) (r m : ℕ) (H H' : Strip.Cutoff.Panel) :=
  ∃ (B : ℝ) (v : Slab.V H'), 0 < B ∧ FormBound H m B ∧ ‖v‖ = 1 ∧
    0 < (⟪v,tick H' m v⟫_ℂ).re ∧
    rating K (H.T^m).trace.re B (⟪v,tick H' m v⟫_ℂ).re ≤ cap r

def maximum (H : Strip.Cutoff.Panel) (m : ℕ) := Strip.Cutoff.raw H 0 ^ m

def optimal (K : ℝ) (m : ℕ) (H H' : Strip.Cutoff.Panel) :=
  rating K (H.T^m).trace.re (maximum H m) (maximum H' m)

lemma trial.upper (w : trial K r m H H') (q : 0 < m) (a : 1 ≤ K)
    (b : 0 < maximum H m) : optimal K m H H' ≤ cap r := by
  obtain ⟨B,f,p,y,t,i,s⟩ := w
  have x := log_le_log b ((form_iff q p.le).mp y)
  have u := tick_rayleigh H' m f
  rw [t,one_pow,mul_one] at u
  have z : log (⟪f,tick H' m f⟫_ℂ).re ≤ log (maximum H' m) := log_le_log i u
  have j : 1 ≤ coefficient K := by unfold coefficient;linarith
  unfold optimal rating
  unfold rating at s
  linarith only [s,mul_le_mul_of_nonneg_left x (sub_nonneg.mpr j),
    mul_le_mul_of_nonneg_left z (zero_le_one.trans j)]

lemma eigen_trial (h : 0 < maximum H m) (q : 0 < m) :
    ∃ f : Slab.V H, ‖f‖ = 1 ∧ (⟪f,tick H m f⟫_ℂ).re = maximum H m := by
  have b : 0 < Fintype.card H.J := by
    by_contra w
    simp only [maximum,Strip.Cutoff.raw,pad,dif_neg w,zero_pow q.ne',lt_self_iff_false] at h
  let i := listing H ⟨0,b⟩
  refine ⟨frame H i,(frame H).orthonormal.1 i,?_⟩
  rw [tick_eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,(frame H).orthonormal.1 i]
  simp only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_one,one_pow,mul_one,
    Complex.ofReal_re,maximum,Strip.Cutoff.raw,pad,dif_pos b,i]

theorem trial_of_optimal (q : 0 < m) (a : 0 < maximum H m) (b : 0 < maximum H' m)
    (w : optimal K m H H' ≤ cap r) : trial K r m H H' := by
  obtain ⟨f,t,u⟩ := eigen_trial b q
  refine ⟨_,f,a,(form_iff q a.le).mpr le_rfl,t,?_,?_⟩
  · rwa [u]
  rwa [u]

#print axioms trial.upper
#print axioms eigen_trial
#print axioms trial_of_optimal

end YMCS.Five.Exterior.Slab.AlongTime.Window
