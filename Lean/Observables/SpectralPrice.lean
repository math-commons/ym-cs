import IntervalConvergence

/-!
# A polynomial bound in the physical empty time, stable under multiplication
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ} {m : α → ℕ}
variable {C D δ : ℝ}


def Priced (f : ℝ → ℂ) (r C : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (S : Finset ℕ) (a : ℕ → ℂ) (L : ℕ → ℕ) (δ : ℝ), 0 ≤ δ →
    (∀ x ∈ Set.Icc (0:ℝ) 1, ‖∑ i ∈ S, a i * (x:ℂ)^(L i)‖ ≤ δ) →
    ‖∑ i ∈ S, a i * f (r + (L i : ℝ)*d)‖ ≤ C*δ

def Spectral (f : ℝ → ℂ) : Prop := ∀ r, 0 < r → ∃ C, 0 ≤ C ∧ Priced f r C

lemma price_real [H.NeBot] (h : SlabLimit k T U V m W f) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : ℝ, 0 < d → ∀ (S : Finset ℕ) (a : ℕ → ℝ) (L : ℕ → ℕ) (δ : ℝ), 0 ≤ δ →
      (∀ x ∈ Set.Icc (0:ℝ) 1, |∑ i ∈ S, a i * x^(L i)| ≤ δ) →
      ‖∑ i ∈ S, (a i:ℂ) * f (r + (L i : ℝ)*d)‖ ≤ C*δ := by
  let R := gapArm h.small hr
  obtain ⟨D,g⟩ := h.estimate
  obtain ⟨c,x⟩ := arm_limit T R U V h.small k
  refine ⟨Real.sqrt (D * Real.exp c ^2),Real.sqrt_nonneg _,?_⟩
  intro d hd S a L δ b e
  let B := gapArm h.small hd
  let u := fun i => ∑ j ∈ S, (a j:ℂ) *
    slabReading k T U V m W i (R.len i+L j*B.len i)
  have q : Tendsto u H (𝓝 (∑ i ∈ S, (a i:ℂ) * f (r+(L i:ℝ)*d))) :=
    tendsto_finsetSum S fun j _ => (h.reaches (gapSample R B (L j))).const_mul _
  have y := ((x.rexp.const_mul δ).pow 2).const_mul D
  have v : ‖∑ i ∈ S, (a i:ℂ) * f (r+(L i:ℝ)*d)‖^2 ≤ D * (δ*Real.exp c)^2 := by
    refine le_of_tendsto_of_tendsto (q.norm.pow 2) y ?_
    filter_upwards [g] with i t
    obtain ⟨c₀,z,j⟩ := t
    have l : 0 < R.len i := by have := R.big i;omega
    refine (integral_poly j (beta_pos _).le (by have := T.big i;omega) l S a
      (fun j => R.len i+L j*B.len i) (fun _ _ => by omega) (δ:=δ) ?_).trans
      (mul_le_mul_of_nonneg_right z (sq_nonneg _))
    intro t ht
    have f₀ := e (t^B.len i) ⟨pow_nonneg ht.1 _,pow_le_one₀ ht.1 ht.2⟩
    have d₀ : ∑ j ∈ S, a j * t^(R.len i+L j*B.len i) =
        (∑ j ∈ S, a j * (t^B.len i)^(L j)) * t^R.len i := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add,mul_comm (L j),pow_mul];ring
    rw [d₀,abs_mul,abs_of_nonneg (pow_nonneg ht.1 (R.len i))]
    exact mul_le_mul_of_nonneg_right f₀ (pow_nonneg ht.1 _)
  rw [show D * (δ*Real.exp c)^2 = D*Real.exp c^2 * δ^2 by ring] at v
  have l := Real.le_sqrt_of_sq_le v
  rwa [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq b] at l

theorem SlabLimit.spectral [H.NeBot] (h : SlabLimit k T U V m W f) : Spectral f := by
  intro r hr
  obtain ⟨C,p,y⟩ := price_real h hr
  refine ⟨C+C,add_nonneg p p,?_⟩
  intro d hd S a L δ hδ q
  have e (x : ℝ) : (∑ i ∈ S, a i * (x:ℂ)^L i).re = ∑ i ∈ S, (a i).re * x^(L i) ∧
      (∑ i ∈ S, a i * (x:ℂ)^L i).im = ∑ i ∈ S, (a i).im * x^(L i) := by
    simp only [← Complex.ofReal_pow,Complex.re_sum,Complex.im_sum,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,and_self]
  have u := y d hd S (fun i => (a i).re) L δ hδ fun x b => by
    rw [← (e x).1]; exact (Complex.abs_re_le_norm _).trans (q x b)
  have v := y d hd S (fun i => (a i).im) L δ hδ fun x b => by
    rw [← (e x).2]; exact (Complex.abs_im_le_norm _).trans (q x b)
  let z := fun i => f (r+(L i:ℝ)*d)
  have l : ∑ i ∈ S, a i*z i = (∑ i ∈ S, ((a i).re:ℂ)*z i) +
      Complex.I * ∑ i ∈ S, ((a i).im:ℂ)*z i := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,← add_mul,mul_comm Complex.I,Complex.re_add_im]
  rw [l,add_mul]
  refine (norm_add_le _ _).trans (add_le_add u ?_)
  rw [norm_mul,Complex.norm_I,one_mul]
  exact v

#print axioms price_real
#print axioms SlabLimit.spectral

end YMCS.Marked.XJ.Match.GapContinuation
