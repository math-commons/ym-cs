import CrossLocality

/-!
# Growth of the weighted gradient and choice of physical rate

The differential identity and the covariance decomposition are inputs.
The choice of the weight only requires a bound on the product C J.
-/

set_option autoImplicit false
noncomputable section
open Finset Real Filter
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Locality

variable {ι : Type} [Fintype ι]
variable {s x y a b J C r : ℝ} {d u : ι → ℝ} {K L : ι → ι → ℝ}

variable {t : ℝ} {v q : ℝ → ℝ}

theorem growth (h : ContinuousOn v (Set.Ici 0))
    (hv : ∀ x, 0 < x → HasDerivAt v (-2*q x) x)
    (e : ∀ x, 0 < x → -(s^2*J)*v x ≤ q x) (p : 0 ≤ t) :
    v t ≤ exp (2*s^2*J*t)*v 0 := by
  let k := -(2*s^2*J)
  let f : ℝ → ℝ := fun z => exp (k*z)
  have y (x : ℝ) : HasDerivAt f (f x * k) x := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id x).const_mul k).exp
  have b : AntitoneOn (f*v) (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun x => f x*k*v x + f x*(-2*q x))
      (convex_Ici 0) ((show Continuous f by unfold f; fun_prop).continuousOn.mul h)
    · intro x a
      rw [interior_Ici] at a
      exact ((y x).mul (hv x a)).hasDerivWithinAt
    intro x a
    rw [interior_Ici] at a
    rw [mul_assoc,← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by unfold k; linarith [e x a])
  have l := b (Set.self_mem_Ici) (show t ∈ Set.Ici (0:ℝ) from p) p
  simp only [Pi.mul_apply,f,k,neg_mul,exp_neg,mul_zero,exp_zero,inv_one,one_mul] at l
  exact (inv_mul_le_iff₀ (exp_pos _)).mp l

structure Flow (s J : ℝ) (d : ι → ℝ) (u : ℝ → ι → ℝ) (K : ℝ → ι → ι → ℝ)
    (L : ι → ι → ℝ) : Prop where
  sym : ∀ t, 0 < t → ∀ i j, K t i j = K t j i
  major : ∀ i j, L i j = L j i
  nn : ∀ i j, 0 ≤ L i j
  bound : ∀ i, ∑ j, L i j ≤ J
  local_part : ∀ t, 0 < t → ∀ i j, 1 < |d i - d j| → K t i j = 0
  mixed : ∀ t, 0 < t → ∀ i j, i ≠ j → -K t i j ≤ L i j*u t i*u t j
  positive : ∀ t, 0 < t → ∀ w : ι → ℝ, 0 ≤ ∑ i, ∑ j, w i*w j*K t i j
  cont : ContinuousOn (fun z => size s d (u z)) (Set.Ici 0)
  energy : ∀ z, 0 < z → HasDerivAt (fun x => size s d (u x)) (-2*dissipation s d (K z)) z

theorem Flow.bound_at {u : ℝ → ι → ℝ} {K : ℝ → ι → ι → ℝ}
    (a : Flow s J d u K L) (h : s ≤ 1) (z : 0 ≤ s) (p : 0 ≤ t) :
    size s d (u t) ≤ exp (2*s^2*J*t) * size s d (u 0) := by
  apply growth (q:=fun z => dissipation s d (K z)) a.cont a.energy _ p
  exact fun x b => weighted h z (a.sym x b) a.major a.nn a.bound
    (a.local_part x b) (a.mixed x b) (a.positive x b)

def CovarianceBound (C J s r a b x : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → x ≤ a*exp (-t/C) + b*exp (s^2*J*t-s*r)

theorem spatial (p : 0 < C) (w : 0 ≤ b) (u : 0 ≤ s) (l : 0 ≤ r)
    (h : s^2*J*C ≤ 1) (v : CovarianceBound C J s r a b x) :
    x ≤ (a+b)*exp (-(s/2)*r) := by
  refine (v (C*(s/2)*r) (by positivity)).trans ?_
  rw [show -(C*(s/2)*r)/C = -(s/2)*r by field_simp,add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) w)
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ s*r by positivity)]

theorem physical {M : ℝ} (p : 0 < C) (w : 0 ≤ b) (u : 0 < M) (l : 0 ≤ r)
    (z : 0 < y) (h : 4*M^2*(y^2*J*C) ≤ 1) (d : 2*M*y ≤ 1)
    (v : ∀ s, 0 < s → s ≤ 1 → CovarianceBound C J s r a b x) :
    x ≤ (a+b)*exp (-M*(y*r)) := by
  have j := spatial p w (show 0 ≤ 2*M*y by positivity) l (by linarith) (v _ (by positivity) d)
  rwa [show -(2*M*y/2)*r = -M*(y*r) by ring] at j

end YMCS.Five.Exterior.Slab.Locality
