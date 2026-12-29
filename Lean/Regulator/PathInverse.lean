import PathNormal
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}


def Bound (l : ℕ+) (d θ K : ℝ) (h : 0 < r) :=
  ∀ M (F : Kernel (fine l M)), Free d θ F → price h (embed _ F : Mat l M) K

lemma slower (b : Bound l d θ K h) (p : 0 < s) (sm : s ≤ r) : Bound l d θ K p := by
  intro M F f
  obtain ⟨V,u,v,w⟩ := b M F f
  exact ⟨V,u,v,lower_rate p.le sm w⟩

theorem path_free_inverse (l : ℕ+) (hd : 0 ≤ d) (a : 0 < θ) (b : θ ≤ 1) :
    ∃ r K, ∃ h : 0 < r, 0 < K ∧ Bound l d θ K h := by
  let q := 1 - θ^2/4
  have u : 0 ≤ 1-θ^2/2 := by nlinarith
  have v : 1-θ^2/2 < q := by unfold q; nlinarith
  have w : q < 1 := sub_lt_self _ (by positivity)
  obtain ⟨k,hk⟩ := choosePower (shell_pos d) u v
  let r : ℝ := ((k+1:ℝ)*2)⁻¹
  have hp : 0 < r := by unfold r; positivity
  have sm : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have e : (k+1:ℝ)*(2*r) = 1 := by rw [← mul_assoc]; exact mul_inv_cancel₀ (by positivity)
  let C := RootCount.price 4 r 0
  have cp : 0 < C := WilsonFree.price_pos hp
  let K := C * (1-(q + C*(shell d*0)))⁻¹ * shell d
  have kp : 0 < K := by
    unfold K
    rw [mul_zero,mul_zero,add_zero]
    exact mul_pos (mul_pos cp (inv_pos.mpr (sub_pos.mpr w))) (shell_pos _)
  refine ⟨r,|(1/5:ℝ)| * K,hp,by positivity,?_⟩
  intro M F f
  have nn := (shell_pos d).le
  obtain ⟨V,m,n,c⟩ := KernelInverse.solve site (TwoFields.corners l M) hp.le (normed F) b
    a.le (normed_bound f) (normed_lower f) nn (u.trans v.le) nn hk
    (by rw [e]; exact square_row f hd a b) (star_row hp f hd sm) cp.le (site_shell hp)
    le_rfl (KernelRows.zero _) (by simpa using w)
  rw [add_zero,normed_embed,mul_smul_comm] at m
  rw [add_zero,normed_embed,smul_mul_assoc] at n
  refine ⟨(1/5 : ℝ) • V,?_,?_,KernelRows.scale c _⟩
  · rw [smul_mul_assoc,m]
  · rw [mul_smul_comm,n]
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
