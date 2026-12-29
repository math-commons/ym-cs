import BoxTranslations

/-!
# The same infinite-volume value along every bounded-aspect exhaustion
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

variable {ι : Type*} {F : Filter ι} {S : ι → ℝ} {B : ι → Period} {M : ℝ}

def Comparable (F : Filter ι) (B : ι → Period) :=
  ∃ (S : ι → ℝ) (M : ℝ), 0 < M ∧ Tendsto S F atTop ∧
    ∀ᶠ j in F, ∀ i, S j ≤ B j i ∧ B j i ≤ M*S j

lemma scale_range (t : Tendsto S F atTop) (v : 0 < M)
    (q : ∀ᶠ j in F, ∀ i, S j ≤ B j i ∧ B j i ≤ M*S j) :
    ∀ᶠ j in F, Range ⌊S j/2⌋₊ (4*M) (B j) := by
  filter_upwards [q,t.eventually (eventually_ge_atTop 4)] with j y p
  have u := Nat.floor_le (show 0 ≤ S j/2 by linarith)
  have f := Nat.lt_floor_add_one (S j/2)
  intro i
  unfold BoxControl.length
  exact ⟨by linarith [(y i).1],(y i).2.trans (by
    rw [mul_comm 4 M,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) v.le)⟩

theorem limit (s : Scalar l r) (h : Function.Injective P.pos) (c : Comparable F B) :
    Tendsto (fun j => physical l P (B j)) F (𝓝 (plane l P)) := by
  obtain ⟨μ,p,t⟩ := all_boxes s
  obtain ⟨C,_,g⟩ := t P h
  obtain ⟨S,M,v,y,q⟩ := c
  have z : Tendsto (fun j => ⌊S j/2⌋₊) F atTop :=
    tendsto_nat_floor_atTop.comp (y.atTop_div_const two_pos)
  have e := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos p))).const_mul C).comp z
  rw [mul_zero] at e
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [scale_range y v q,z.eventually (g (4*M))] with i a b
  exact (b _ a).2

lemma cubes : Comparable atTop (fun n => periods n n n) := by
  refine ⟨length,1,one_pos,?_,Eventually.of_forall fun n i => ?_⟩
  · exact ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop two_pos).atTop_div_const
      (by norm_num : (0:ℝ)<3)
  rw [one_mul];fin_cases i <;> exact ⟨le_rfl,le_rfl⟩

lemma cube_limit (s : Scalar l r) (h : Function.Injective P.pos) :
    Tendsto (fun n => view l P n n n) atTop (𝓝 (plane l P)) :=
  limit s h cubes

#print axioms scale_range
#print axioms limit
#print axioms cubes
#print axioms cube_limit

end YMCS.Marked.InfiniteBox
