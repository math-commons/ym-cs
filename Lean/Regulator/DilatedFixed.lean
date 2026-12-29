import DilationRules

open Filter Finset Topology
open scoped Classical
namespace YMCS.ClassicalTail
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation Degrees ImplicitRows
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {d K C ρ ε : ℝ}

variable {X Z : I → Series J} {T : J → Series J}
  {N U : I → Series (I ⊕ J)}

variable (s : 0 < ρ) (e : ρ ≤ 1)


lemma equal [Fintype I] (n : Rows p (Sum.elim p q) hr (1/8) N)
    (b : Rows q q hr (1/2) T) (a : Rows p q hr (1/2) X) (u : Stationary N T X)
    (c : Rows p q hr (1/2) Z) (v : Stationary N T Z) : X = Z := by
  have h : Small p q hr 0 N T := ⟨fun i => by rw [Pi.zero_apply,zeroCost]; norm_num,n,b⟩
  have f : step 0 N T X = X := funext fun i => by simpa [step] using (u i).symm
  have g : step 0 N T Z = Z := funext fun i => by simpa [step] using (v i).symm
  have e := contracts h a c
  rw [f,g] at e
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := X) (y := Z)])

include s e

lemma radial_row (i : J) : dilate ρ (variableRow i) = ρ • variableRow i := by
  rw [radial s e,readsRow]
  rfl

lemma radial_half (a : Rows p q hr (1/2) X) :
    Rows p q hr (1/2) (fun i => dilate ρ (X i)) := by
  intro i
  have b := dilate_cost s.le e (w q hr {p i}) (X i) 0
  rw [whole,pow_zero,one_mul] at b
  exact b.trans (a i)

lemma scaled_half (a : Rows p q hr (1/2) X) : Rows p q hr (1/2) (ρ • X) := by
  intro i
  rw [Pi.smul_apply,scaleCost,abs_of_pos s]
  exact (mul_le_of_le_one_left (SpatialCost.nonneg _ _) e).trans (a i)

def rescaled (ρ : ℝ) (N : I → Series (I ⊕ J)) (i : I) := ρ⁻¹ • dilate ρ (N i)

theorem at_small (b : Rows q q hr (1/2) T) (a : Rows p q hr (1/2) X)
    (f : Stationary (rescaled ρ N) T X) : Stationary N (ρ • T) (ρ • X) := by
  intro i
  have z := f i
  rw [rescaled,subst_smul _ _ _ (fun j => (row_norm _ _ _ _ (joins b a) j).trans
    (by norm_num)),← dilate_law s.le e] at z
  rw [Pi.smul_apply,z,smul_inv_smul₀ s.ne']
  exact congrArg _ (show ρ • Sum.elim X T = Sum.elim (ρ • X) (ρ • T) by
    funext j; cases j <;> rfl)

end
end YMCS.ClassicalTail
