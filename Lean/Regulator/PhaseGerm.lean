import StationaryLedger
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}
open Cells
variable {J : Laws (fine l M)} {D : Window l M}

variable {K H T C L δ q d : ℝ} {w : ℕ → ℝ} {R : ℕ}
    {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SeriesGradient
variable {ι : Type}

lemma lipschitz_read {I : Type} [Fintype I] (P : Series I) {u v : I → ℝ}
    (p : ‖u‖ < 1/2) (q : ‖v‖ < 1/2) :
    ‖evaluateReal P u - evaluateReal P v‖ ≤ ‖P‖ * ‖u-v‖ := by
  have h (z) (a : z ∈ Metric.ball (0:I → ℝ) (1/2)) : ‖z‖ < 1/2 := by
    simpa using a
  refine (convex_ball (0:I → ℝ) (1/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z a => (YMCS.SeriesGradient.derivative P z (h z a)).differentiableAt) ?_
    (by simpa using q) (by simpa using p)
  intro z a
  rw [(YMCS.SeriesGradient.derivative P z (h z a)).fderiv]
  exact (tsum_of_norm_bounded (absolute P).1.hasSum (fun m => slope_norm P m z
    (h z a).le)).trans (absolute P).2

theorem direction_move {ζ z : ℂ} (a : ‖ζ‖ = 1) (b : Y.a V ≠ 0)
    (p : 0 < c) (k : Y.a U = (c:ℂ)*Y.a V*Complex.exp z) :
    ‖direction ζ Y U - direction ζ Y V‖ ≤ ‖z‖ := by
  have t (X) : direction ζ Y X = ζ*ph (Y.a X) := by rw [direction,ph,mul_div_assoc]
  have j := ph_log z 0
  rw [Complex.exp_zero,ph_positive one_pos,Complex.zero_im,sub_zero] at j
  have n : ph (c:ℂ) = 1 := ph_positive (Complex.pos_iff.mpr ⟨p,rfl⟩)
  rw [t,t,← mul_sub,norm_mul,a,one_mul,k,ph_mul,ph_mul,n,one_mul,← mul_sub_one,
    norm_mul,norm_ph b,one_mul]
  exact j.trans (Complex.abs_im_le_norm _)

/-- A fixed coordinate map on the terminal grid. The multiplier may
vary arbitrarily with the field and history, provided it is positive. -/
structure Germ (Y : ι → Laws M) (V : Field M) where
  I : Type
  finite : Fintype I
  u : Field M → I → ℝ
  cont : ContinuousAt u V
  C : ℝ
  log : ι → Series I
  bound : ∀ i, ‖log i‖ ≤ C
  small : ∀ᶠ U in 𝓝 V, ∀ j, |u U j| < 1/2
  ratio : ∀ᶠ U in 𝓝 V, ∀ i, ∃ c : ℝ, 0 < c ∧
    (Y i).a U = (c:ℂ)*(Y i).a V*Complex.exp
      (evaluateReal (log i) (u U)-evaluateReal (log i) (u V))

end
end YMCS.Torus.Vacuum.Forest
