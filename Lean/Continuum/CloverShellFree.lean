import CloverShellResize
/-! The exact scalar theorem controls the comparison price on the macroscopic half and full cubes. The divergent volume term cancels identically. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {δ : ℝ} {i : ℕ}

lemma slab_count (h : 0 < i) : Forest.count (slab i) = 32 * (i:ℝ)^3 := by
  have f (N : Shape) : Fintype.card (Site N) = ∏ j, (N j).val := by simp [Site]
  simp [Forest.count,f,slab_dim h,Axis,Fin.prod_univ_three]
  ring

lemma volume_double (δ : ℝ) (r : Mesh 1) :
    2 * volumeRatio (thinBox δ r) = volumeRatio (wideBox δ r) := by
  apply mul_right_cancel₀ (show (Fintype.card (Site (cube r.ref)):ℝ) ≠ 0 from by positivity)
  have a := cube_vol (thinBox δ r)
  have b := cube_vol (wideBox δ r)
  change volumeRatio (thinBox δ r) * (Fintype.card (Site (cube r.ref)):ℝ) =
    Forest.count (slab (blocks δ r)) at a
  change volumeRatio (wideBox δ r) * (Fintype.card (Site (cube r.ref)):ℝ) =
    Forest.count (board 1 (blocks δ r)) at b
  rw [mul_assoc,a,b,slab_count (blocks_pos δ r),board_count (blocks_pos δ r)]
  ring

def free (β : ℝ) (k : ℤ) (i : ℕ) := surplus (fun M => (Z M β k).re) i

theorem free_eq (δ : ℝ) (r : Mesh 1) (k : ℤ) :
    free (beta 1 r.a) k (blocks δ r) = 2*balance (thinBox δ r) k 1 - balance (wideBox δ r) k 1 := by
  rw [balance,balance,← volume_double δ r]
  simp only [mul_one,thinBox,wideBox,free,surplus]
  ring

theorem free_limit (a : Tendsto (fun i => (r i).a) l (𝓝 0)) (p : 0 < δ) (k : ℤ) :
    ∃ y, Tendsto (fun i => free (beta 1 (r i).a) k (blocks δ (r i))) l (𝓝 y) := by
  have g : thinPeriod δ ∈ sizes := by intro d; unfold thinPeriod; split <;> positivity
  have j : widePeriod δ ∈ sizes := fun _ => mul_pos (by norm_num) p
  obtain ⟨y,t⟩ := balance_limit k g zero_lt_one
  obtain ⟨z,u⟩ := balance_limit k j zero_lt_one
  refine ⟨2*y-z,(((t.comp (thin_limit a p)).const_mul 2).sub
    (u.comp (wide_limit a p))).congr fun i => (free_eq _ _ _).symm⟩

end YMCS.Marked.Shell
end
