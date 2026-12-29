import ReferenceDisk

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


def energyAt (ρ : ℝ) (F : Series I) := (ρ^2)⁻¹ • dilate ρ F

include s e
lemma energy_subst (F : Series I)
    (a : ∀ i, ‖X i‖ ≤ 1) (b : ∀ i, ‖Z i‖ ≤ 1)
    (f : (fun i => dilate ρ (Z i)) = ρ • X) :
    subst (energyAt ρ F) X = energyAt ρ (subst F Z) := by
  rw [energyAt,subst_smul _ _ _ a,energyAt,radial_subst s e F b,f,dilate_law s.le e]

lemma energy_cut (n : ℕ) (F : Series I) :
    fromDegree n (energyAt ρ F) = energyAt ρ (fromDegree n F) := by
  rw [energyAt,cutoff_smul,cutoff_dilate s e]
  rfl

lemma price_at (W : Weight (I →₀ ℕ)) (F : Series I) (n : ℕ) :
    cost W (energyAt ρ (fromDegree (n+2) F)) ≤ ρ^n * cost W F := by
  rw [energyAt,scaleCost,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (dilate_cost s.le e W F (n+2)) (by positivity)).trans_eq ?_
  rw [pow_add]; field_simp

theorem energy_reference (A : Series J) (Q : Series I) (F : Series (I ⊕ J))
    (a : Rows p q hr (1/2) X) (b : Rows p q hr (1/2) Z)
    (t : Rows q q hr (1/2) T) (y : ∀ j, dilate ρ (T j) = ρ • T j)
    (f : (fun i => dilate ρ (Z i)) = ρ • X) :
    polynomial (energyAt ρ A) (energyAt ρ Q) (energyAt ρ F) X T =
    energyAt ρ (polynomial A Q F Z T) := by
  have u : (fun j => dilate ρ (Sum.elim Z T j)) = ρ • Sum.elim X T := by
    funext j
    cases j with
    | inl i => exact congrFun f i
    | inr i => exact y i
  have g : (1:ℝ)/2 ≤ 1 := by norm_num
  rw [polynomial,energy_cut s e,
    energy_subst s e _ (fun i => (row_norm _ _ _ _ a i).trans g)
      (fun i => (row_norm _ _ _ _ b i).trans g) f,
    energy_subst s e _ (fun i => (row_norm _ _ _ _ (joins t a) i).trans g)
      (fun i => (row_norm _ _ _ _ (joins t b) i).trans g) u]
  simp only [polynomial,energyAt,radial_add s e,smul_add]

end
end YMCS.ClassicalTail
