import EnergyBlocks

/-!
# The stationary Gram matrix is the spatial cluster limit, including fixed offsets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}

variable [CompleteSpace E]

def vectors (A : CommonTime.Flow E) (φ : StateWord → E) (h : Room w.data B) (s : ℝ≥0)
    (i : ℕ) := vacuumPart A (φ (block w h (i • s)))

lemma vacuum_left (A : CommonTime.Flow E) (x y : E) :
    ⟪y,vacuumPart A x⟫_ℂ = ⟪vacuumPart A y,vacuumPart A x⟫_ℂ := by
  have p := vac_rest A y _ (vac_fixed A x)
  rw [← inner_conj_symm,inner_sub_left] at p
  apply sub_eq_zero.mp
  apply (starRingEnd ℂ).injective
  rw [map_zero]
  exact p

theorem give_gram (g : Theory l A φ) (h : Room w.data B) (s : ℝ≥0) :
    Realized (gram (vectors A φ h s)) (column A s (φ w) (φ w)) (vectors A φ h s)
      (conj (InfiniteBox.sign w.data) • φ empty) := by
  refine ⟨rfl,?_,?_⟩
  · funext i
    unfold coordinate column vectors
    rw [inner_smul_left,starRingEnd_apply,starRingEnd_apply,star_star,slab_mean g h]
    have y := vac_rest A (φ (block w h (i • s))) _ g.vacuum.2
    rw [_root_.inner_sub_right] at y
    rw [sub_eq_zero.mp y]
  rw [norm_smul,RCLike.norm_conj,FiniteRead.parity_unit w,g.vacuum.1,one_mul]

theorem offset_limit (v : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (o : 0 < μ) (z : Gap A μ) (X Y : StateWord) (p : InfiniteBox.sign Y.data = 1)
    (γ : ℝ → Period) (t : Tendsto (fun i => γ i 0) atTop atTop) :
    Tendsto (fun i => Space.corr l X.data (reflect Y.data) (γ i)) atTop
      (𝓝 ⟪vacuumPart A (φ Y),vacuumPart A (φ X)⟫_ℂ) := by
  obtain ⟨Z,b⟩ := common_tail v a g o z X.upper.1 (reflect_inj Y.upper.1)
  have j := (b 0).limit (γ:=axis 0) o
    (by simp only [axial]; exact tendsto_id)
  have e := mixing v a g (escaping_axis (by decide : (0:Axis) ≠ 2)) (φ X) (φ Y)
  rw [vacuum_left] at e
  have q := tendsto_nhds_unique (j.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) (e.congr fun i => by
    rw [travel_entry a g,p,one_mul,flat_axial (by decide : (0:Axis) ≠ 2)]
    rfl)
  rw [← q]
  exact (b 0).limit (γ:=γ) o t

#print axioms vacuum_left
#print axioms give_gram
#print axioms offset_limit

end YMCS.Marked.InfiniteBox.Doubling
