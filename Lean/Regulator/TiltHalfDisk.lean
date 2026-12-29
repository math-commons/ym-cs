import Annulus
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

def upper := {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ 4}

lemma closed : IsClosed upper :=
  (isClosed_le continuous_const continuous_im).inter
    (isClosed_le continuous_norm continuous_const)

lemma edge {z : ℂ} (hz : z ∈ frontier upper) : z.im = 0 ∨ ‖z‖ = 4 := by
  have h := frontier_subset_closure hz
  rw [closed.closure_eq] at h
  by_contra! hn
  have a : IsOpen {w : ℂ | 0 < w.im ∧ ‖w‖ < 4} :=
    (isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_norm continuous_const)
  exact hz.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (a.mem_nhds (x := z) ⟨lt_of_le_of_ne h.1 (Ne.symm hn.1),lt_of_le_of_ne h.2 hn.2⟩)
      (fun _ hx => ⟨hx.1.le,hx.2.le⟩)))

lemma bounded : Bornology.IsBounded upper := by
  apply (isBounded_closedBall : Bornology.IsBounded (closedBall (0:ℂ) 4)).subset
  exact fun z hz => mem_closedBall_zero_iff.mpr hz.2

def barrier (z : ℂ) := (z*z - 9*I*z)/16

lemma harmonic (z : ℂ) :
    (barrier z).re = (z.re*z.re - z.im*z.im + 9*z.im)/16 := by
  unfold barrier
  norm_num [Complex.div_re,Complex.mul_re,Complex.mul_im]

lemma flat {z : ℂ} (h : z.im = 0) : 0 ≤ (barrier z).re := by
  rw [harmonic,h]
  nlinarith

lemma arc {z : ℂ} (h : 0 ≤ z.im) (b : ‖z‖ = 4) : 1 ≤ (barrier z).re := by
  have v : z.im ≤ 4 := (im_le_norm z).trans_eq b
  have e : z.re*z.re + z.im*z.im = 4^2 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,b]
  rw [harmonic]
  nlinarith only [e,h,mul_nonneg h (sub_nonneg.mpr v)]

lemma middle : (barrier I).re = 1/2 := by rw [harmonic]; norm_num

end TiltDisk
end YMCS.SignedCover
end
