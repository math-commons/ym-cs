import FirstMass
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PhysicalRows
open CountableRows Vertices Torus Torus.Vacuum
noncomputable section
variable {ι α : Type} [LinearOrder ι] [Fintype ι] {P Q : Parameters}
  {V : Input ι α Colour.Triple ℂ} {src : α → Bool} {q : ℝ}

def amplitude (P : Parameters) := (3 * Real.exp 8 * P.r^2)⁻¹

lemma amplitude_pos (P : Parameters) : 0 < amplitude P := by
  have := P.rp
  unfold amplitude
  positivity

def insertSquare (P : Parameters) (V : Input ι α Colour.Triple ℂ) (src : α → Bool) :
    Input ι (α ⊕ ι × Axis) Colour.Triple ℂ where
  S := Sum.elim V.S (fun j => {j.1})
  p := Sum.elim V.p (fun _ => 2)
  pos := by rintro (a|j); exact V.pos a; exact (by norm_num : 1 ≤ (2:ℕ))
  d := Sum.elim V.d (fun _ => 2)
  extra := by rintro (a|j); exact V.extra a; exact Or.inl rfl
  loc := fun | .inl a => V.loc a | .inr j => fun _ => j.1
  incl := by rintro (a|j) h; exact V.incl a h; exact mem_singleton_self _
  coord := fun | .inl a => V.coord a | .inr j => fun _ x => x j.2
  meas := by
    rintro (a|j) h
    · exact V.meas a h
    · exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) _).measurable
  odd := by rintro (a|j) h x; exact V.odd a h x; rfl
  unit := by rintro (a|j) h x; exact V.unit a h x; exact PiLp.norm_apply_le x _
  coeff := Sum.elim (fun a => if src a = false then V.coeff a else 0) (fun _ => ↑(amplitude P))

def squareFlag (i : α ⊕ ι × Axis) := i.isRight

lemma added_price (P : Parameters) (A : Finset (ι × Axis)) (i : ι) :
    ∑ x ∈ A, (if i ∈ ({x.1}:Finset ι) then
      Real.exp 8 * (amplitude P * P.r^2) else 0) ≤ 1 := by
  have p := P.rp
  have u := amplitude_pos P
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => ?_)) ?_
  · split <;> positivity
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · simp only [mem_singleton,if_true,sum_const,card_univ,show Fintype.card Axis = 3 by
      simp [Axis],nsmul_eq_mul,Nat.cast_ofNat]
    unfold amplitude
    exact le_of_eq (by field_simp)
  · intro j _ n
    simp [Ne.symm n]
  · simp

end
end YMCS.PhysicalRows
