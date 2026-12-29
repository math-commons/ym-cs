import CompactContinuation
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open scoped Matrix.Norms.L2Operator

lemma inverse_small (U : SU) : op.d U⁻¹ 1 = op.d U 1 := by
  rw [← op.right U,inv_mul_cancel,one_mul]
  simp only [deq,dist_comm]

lemma word_small (p : List Dir) (e : 0 < r) :
    ∃ z : ℝ, 0 < z ∧ ∀ {N : Shape} {V : Field N}, Small z V →
      ∀ x, dist ((links V).along x p) 1 < r := by
  induction p generalizing r with
  | nil => exact ⟨1,one_pos,fun _ x => by simpa [Links.along] using e⟩
  | cons i p ih =>
    have g : Continuous (fun p : SU × SU => p.1 * p.2) := continuous_fst.mul continuous_snd
    obtain ⟨u,a,h⟩ := Metric.continuousAt_iff.mp (g.continuousAt (x := (1,1))) r e
    obtain ⟨z,b,w⟩ := ih a
    refine ⟨min z u,lt_min b a,fun {N V} s x => ?_⟩
    have k : dist ((links V).U x i) 1 < u := by
      rw [← deq]
      simp only [links]
      split
      · rw [inverse_small]
        exact small_mono s (min_le_right _ _) _
      · exact small_mono s (min_le_right _ _) _
    have t := h (x := ((links V).U x i,(links V).along (x+(links V).shift i) p))
      (by rw [Prod.dist_eq]; exact max_lt k (w (small_mono s (min_le_left _ _)) _))
    simpa only [Links.along,one_mul] using t

def meanOf {J : Type} [Fintype J] (w : J → ℂ) (U : J → SU) :=
  avg w (fun j => (U j).val)

lemma mean_cont {J : Type} [Fintype J] (w : J → ℂ) :
    Continuous (meanOf w) := by
  refine continuous_matrix (fun i j => ?_)
  exact continuous_finsetSum _ (fun r _ => continuous_const.mul
    ((continuous_apply r).subtype_val.matrix_elem i j))

lemma good_mean {J : Type} [Fintype J] (w : J → ℂ) (hs : ∑ j, w j = 1)
    (p : J → List Dir) :
    ∃ z : ℝ, 0 < z ∧ ∀ {N : Shape} {V : Field N}, Small z V →
      ∀ x, 1/2 < Prediction.size (meanOf w (fun j => (links V).along x (p j))) := by
  have ho : meanOf w 1 = 1 := by
    ext i j
    simp only [meanOf,avg,of_apply,Pi.one_apply,show (1:SU).val = (1:Block) from rfl,
      ← sum_mul,hs,one_mul]
  have y : (1:ℝ)/2 < Prediction.size (meanOf w 1) := by norm_num [ho,Prediction.size]
  obtain ⟨r,e,f⟩ := Metric.mem_nhds_iff.mp
    (((cont_size.comp (mean_cont w)).tendsto 1).eventually (lt_mem_nhds y))
  have v : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i : J, ∀ {N : Shape} {V : Field N}, Small s V →
      ∀ x, dist ((links V).along x (p i)) 1 < r := by
    apply eventually_all.mpr
    intro i
    obtain ⟨z,b,g⟩ := word_small (p i) e
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds b)] with s a
    exact fun {N V} h => g (small_mono h (le_of_lt a))
  obtain ⟨s,d,u⟩ := (v.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)).exists
  exact ⟨s,u,fun {N V} k x => f ((dist_pi_lt_iff e).mpr (fun i => d i k x))⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
