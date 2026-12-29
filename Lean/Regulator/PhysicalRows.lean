import SourceRows
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PhysicalRows
open CountableRows Vertices
noncomputable section

variable {ι α E : Type} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
  [MeasurableSpace E] {P Q : Parameters} {V : Input ι α E ℂ} {src : α → Bool} {q : ℝ}

/-- No change to the balls or monomials. The tested coefficient
budget is doubled and the bookkeeping radius is set to the step. -/
structure Setup (P Q : Parameters) (q : ℝ) : Prop where
  step : Q.t = P.t
  radius : Q.r = P.r
  size : Q.δ = P.δ
  cost : Q.C = 2*P.C
  large : 1 ≤ q
  cap : Q.C*(Q.δ/Q.r) + SourceRows.cost Q q ≤ 1/4
  tiny : Q.C*(Q.t/Q.r) + SourceRows.cost Q q ≤ 1/524288
  unit : Q.u = Q.t

def alter (V : Input ι α E ℂ) (src : α → Bool) (L : Bool → ℂ →ₗ[ℝ] ℂ) :=
  { V with coeff := fun a => L (src a) (V.coeff a) }

variable (L : Bool → ℂ →ₗ[ℝ] ℂ)

omit [Fintype ι] in
theorem budget (p : Setup P Q q) (h : Row V P)
    (a : ∀ i z, ‖L i z‖ ≤ 2*‖z‖) (src : α → Bool) : Row (alter V src L) Q := by
  intro F i
  rw [p.cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h F i) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [Input.charge,alter,p.radius]
  rw [mul_left_comm 2,← mul_assoc 2]
  have r := P.rp
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (a _ _) (pow_nonneg r.le _)) (Real.exp_pos _).le

omit [LinearOrder ι] [Fintype ι] in
lemma term_eq (p : Setup P Q q) (src : α → Bool) (X : ι → E) (a : α) :
    (alter V src L).term Q X a = L (src a) (V.term P X a) := by
  simp only [Input.term,alter,map_smul,Input.clip,p.size,p.step]
  rfl

lemma subseries (h : Row V P) (src : α → Bool) (i : Bool) (X : ι → E) :
    HasSum (fun a => if src a = i then V.term P X a else 0) (SourceRows.part V P src i X) := by
  have k := terms V P (fixed V P h) X
  have e : {a | src a = i}.indicator (V.term P X) =
      fun a => if src a = i then V.term P X a else 0 := by ext; simp [Set.indicator]
  simpa only [e,SourceRows.part] using (k.indicator {a | src a = i}).hasSum

lemma mapped (p : Setup P Q q) (h : Row V P) (src : α → Bool) (i : Bool) (X : ι → E) :
    SourceRows.part (alter V src L) Q src i X = L i (SourceRows.part V P src i X) := by
  have e := (subseries h src i X).map (L i) (L i).continuous_of_finiteDimensional
  refine (tsum_congr ?_).trans e.tsum_eq
  intro a
  rw [term_eq L p]
  by_cases u : src a = i <;> simp [u]

lemma recombine (h : Row V P) (src : α → Bool) (X : ι → E) :
    SourceRows.part V P src false X + SourceRows.part V P src true X =
      ∑' a, V.term P X a := by
  refine (((subseries h src false X).add (subseries h src true X)).congr_fun ?_).tsum_eq.symm
  intro a
  cases src a <;> simp

end
end YMCS.PhysicalRows
