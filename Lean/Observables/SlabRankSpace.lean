import SlabRankLimit

/-!
# The selected vector is perpendicular to every invariant state
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

def fixedSpace (A : CommonTime.Flow E) : Submodule ℂ E :=
  LinearMap.ker (A.T 1 - ContinuousLinearMap.id ℂ E).toLinearMap

lemma fixed_iff (x : E) : x ∈ fixedSpace A ↔ invariant A x := by
  change A.T 1 x - x = 0 ↔ _
  exact ⟨fun h => CommonTime.invariant_of_one A (sub_eq_zero.mp h),fun h => sub_eq_zero.mpr (h 1)⟩

lemma fixed_closed (A : CommonTime.Flow E) : IsClosed (fixedSpace A : Set E) :=
  (A.T 1 - ContinuousLinearMap.id ℂ E).isClosed_ker

lemma read_quad (t : Theory l A φ) (W : Fin m → StateWord) (j : ℕ) (b : Fin m → ℂ) :
    quad (atShift l W j) b = ‖A.T j (∑ i, b i • φ (W i))‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  simp only [map_sum,map_smul,t.shifts.2]
  simp only [inner_sum,sum_inner,Finset.mul_sum,inner_smul_right,
    inner_smul_left,t.products.inner]
  unfold quad atShift
  refine congrArg Complex.re (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
  ring

lemma orthogonal_of_decay {x : E} (p : 0 < μ)
    (b : ∀ j : ℕ, timeWeight μ j * ‖A.T j x‖^2 ≤ ‖x‖^2) : excited A x := by
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos p))).mul_const ‖x‖
  rw [zero_mul] at z
  have h : Tendsto (fun j : ℕ => A.T j x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun j => ?_)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← exp_nat_mul,← exp_nat_mul]
    push_cast
    rw [show (2:ℝ)*(j*(-μ)) = -(2*j*μ) by ring,exp_neg,inv_mul_eq_div,le_div_iff₀
      (exp_pos _),mul_comm]
    exact b j
  intro y v
  have a := (tendsto_const_nhds (x:=y)).inner h (𝕜:=ℂ)
  rw [inner_zero_right] at a
  exact tendsto_nhds_unique tendsto_const_nhds (a.congr fun (j : ℕ) => (A.symm j y x).symm.trans
    (by rw [v j]))

theorem dependent_mod_invariants (t : Theory l A φ) (f : Replicas.Profile l F₀)
    (a : Fast (Stress.rect F₀) z d (pref d) μ) (p : 0 < d) (v : 0 < μ)
    (q : d^2 < m) (W : Fin m → StateWord) :
    ∃ b : Fin m → ℂ, ‖b‖ = 1 ∧ excited A (∑ i, b i • φ (W i)) := by
  obtain ⟨b,g,h⟩ := rank_combination f a p v q W
  refine ⟨b,g,orthogonal_of_decay (half_pos v) (fun j => ?_)⟩
  have e := h j
  rw [read_quad t,read_quad t,Nat.cast_zero,A.start] at e
  exact e

#print axioms fixed_iff
#print axioms fixed_closed
#print axioms read_quad
#print axioms orthogonal_of_decay
#print axioms dependent_mod_invariants

end YMCS.Marked.InfiniteBox
