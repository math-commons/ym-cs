import OrientedFluctuation

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ}

variable (p : J → Point N 1) (hr : 0 ≤ r)

lemma at_base (a : State N) (X : A (J →₀ ℕ)) :
    cost ((actual site p hr).edge a a) X = cost (w p hr {site a}) X := by
  simp only [cost,actual,positions,w,Set.insert_eq_of_mem (Set.mem_insert _ _),Set.singleton_union]

lemma carry (a b : State N) (z : ℂ) (X : A (J →₀ ℕ)) :
    cost ((actual site p hr).edge a b) (atom 0 z * X) ≤
      Real.exp (r*dist (site a) (site b)) * ‖z‖ * cost (w p hr {site b}) X := by
  refine (SpatialCost.multiply _ _ _ ((actual site p hr).join a b b) _ _).trans_eq ?_
  rw [atomCost,atZero,at_base]

lemma send (a b : State N) (z : ℂ) (X : A (J →₀ ℕ)) :
    cost ((actual site p hr).edge a b) (atom 0 z * X) ≤
      Real.exp (r*dist (site a) (site b)) * ‖z‖ * cost (w p hr {site a}) X := by
  rw [mul_comm (atom _ _)]
  refine (SpatialCost.multiply _ _ _ ((actual site p hr).join a a b) _ _).trans_eq ?_
  rw [atomCost,atZero,at_base,mul_comm]

def spinWeight (i : Axis) (b : Bool) (s t : Spin) :=
  (if b then (1 + gamma i) s t else (1 - gamma i) s t) / 2

lemma weight_norm (i : Axis) (b : Bool) (s t : Spin) : ‖spinWeight i b s t‖ ≤ 1 := by
  have h : ‖gamma i‖ = 1 := CStarRing.norm_of_mem_unitary
    (show gamma i ∈ unitary _ from ⟨by rw [gamma_star,gamma_sq],by rw [gamma_star,gamma_sq]⟩)
  rw [spinWeight,norm_div]
  split
  · refine (div_le_iff₀ (by norm_num : (0:ℝ) < ‖(2:ℂ)‖)).mpr ?_
    refine (entryBound _ _ _).trans ((norm_add_le _ _).trans ?_)
    rw [h,norm_one]
    norm_num
  · refine (div_le_iff₀ (by norm_num : (0:ℝ) < ‖(2:ℂ)‖)).mpr ?_
    refine (entryBound _ _ _).trans ((norm_sub_le _ _).trans ?_)
    rw [h,norm_one]
    norm_num

def source (b : Bool) (a c : State N) := if b then c.1 else a.1
def target (b : Bool) (a c : State N) := if b then a.1 else c.1

def factor (i : Axis) (b : Bool) (a c : State N) :=
  spinWeight i b a.2.2 c.2.2 * seam (source b a c) i

lemma factor_norm (i : Axis) (b : Bool) (a c : State N) : ‖factor i b a c‖ ≤ 1 := by
  rw [factor,norm_mul]
  have h : ‖seam (source b a c) i‖ = 1 := by unfold seam; split <;> simp
  rw [h,mul_one]
  exact weight_norm _ _ _ _

abbrev Noise (N : Shape) (J : Type) := Bool → Site N × Axis → Color → Color → A (J →₀ ℕ)

def NearEdge (F : Noise N J) (z : ℝ) :=
  ∀ b e c d, cost (w p hr {locate e.1}) (F b e c d) ≤ z

def hopShift (F : Noise N J) (i : Axis) (b : Bool) : Coeff N J :=
  Matrix.of fun a c => if step (source b a c) i = target b a c then
    atom 0 (factor i b a c) * F b (source b a c,i) a.2.1 c.2.1 else 0

lemma step_cost {F : Noise N J} {z : ℝ} (hn : 0 ≤ z) (h : NearEdge p hr F z)
    (i : Axis) (b : Bool) (a c : State N) :
    cost ((actual site p hr).edge a c) (hopShift F i b a c) ≤ Real.exp r * z := by
  rw [hopShift,of_apply]
  split
  next e =>
    have d : dist (site a) (site c) ≤ 1 := by
      have t := step_len (source b a c) i
      rw [e] at t
      cases b
      · exact t
      · rw [dist_comm]; exact t
    have k : Real.exp (r * dist (site a) (site c)) * ‖factor i b a c‖ ≤ Real.exp r :=
      (mul_le_of_le_one_right (Real.exp_pos _).le (factor_norm _ _ _ _)).trans
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right hr d))
    refine le_trans ?_ (mul_le_mul k (h b (source b a c,i) a.2.1 c.2.1)
      (SpatialCost.nonneg _ _) (Real.exp_pos _).le)
    cases b
    · exact send p hr _ _ _ _
    · exact carry p hr _ _ _ _
  · rw [zeroCost]; positivity


end
end YMCS.Torus.WilsonFree
