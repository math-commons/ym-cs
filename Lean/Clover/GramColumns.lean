import WilsonRooted
/-!
# Column control for the analytic Wilson perturbation
-/
set_option autoImplicit false
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Gram
noncomputable section
variable {N : Shape}
open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}


lemma edge_symm (p : J → Point N 1) (hr : 0 ≤ r) (a b : State N)
    (f : Series J) :
    cost ((actual site p hr).edge a b) f =
      cost ((actual site p hr).edge b a) f := by
  have eq (m : J →₀ ℕ) : SpatialCost.positions site p a b m =
      SpatialCost.positions site p b a m := Set.insert_comm _ _ _
  simp only [cost,actual,eq]

lemma reverse (i : Axis) (b : Bool) (a c : State N)
    (h : step (source b c a) i = target b c a) : c.1 = neighbor i (!b) a.1 := by
  apply connected i (!b) a c
  cases b <;> exact h

lemma hop_column {F : Noise N J} {z : ℝ} (hn : 0 ≤ z) (h : NearEdge p hr F z)
    (i : Axis) (b : Bool) :
    Rows (actual site p hr) (hopShift F i b)ᵀ (4 * (Real.exp r * z)) := by
  intro a
  simp only [transpose_apply]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (neighbor i (!b) a.1)]
  · refine (sum_le_sum (g := fun _ => Real.exp r*z) fun c _ => ?_).trans_eq ?_
    · rw [edge_symm]
      exact step_cost p hr hn h i b (neighbor i (!b) a.1,c) a
    simp [Color,Spin]
  · intro y _ e
    apply sum_eq_zero
    intro c _
    rw [hopShift,of_apply,if_neg (fun t => e (reverse _ _ a (y,c) t)),zeroCost]
  · simp

lemma columns {F : Noise N J} {z : ℝ} (hn : 0 ≤ z) (h : NearEdge p hr F z) :
    Rows (actual site p hr) (WilsonFree.assemble F)ᵀ (24 * Real.exp r * z) := by
  unfold WilsonFree.assemble
  simp only [transpose_neg,transpose_sum,transpose_add]
  apply KernelInverse.negate
  refine KernelRows.mono (KernelRows.assemble univ _ (fun _ => 4*(Real.exp r*z) + 4*(Real.exp r*z))
    (fun i _ => KernelRows.pair (hop_column hn h i false) (hop_column hn h i true))) ?_
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

def adj (T : Coeff N J) : Coeff N J := (Tᵀ).map reflected

lemma adj_read (T : Coeff N J) {v : Value (J →₀ ℕ)} (hv : RealPoint v) :
    ev v (adj T) = (ev v T)ᴴ := by
  ext i j
  simp only [ev,adj,Matrix.map_apply,transpose_apply,conjTranspose_apply,reflect_eval v hv]

theorem adj_cost {T : Input N J} (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4) (ht : Fits p hr T 1) :
    Rows (actual site p hr) (adj (perturb ρ T)) (192 * Real.exp r * ρ) := by
  intro a
  simp only [adj,Matrix.map_apply,reflect_cost]
  rw [show 192 * Real.exp r * ρ = 24 * Real.exp r * (8*ρ) by ring]
  exact columns (F := part T ρ) (p := p) (hr := hr) (by positivity : 0 ≤ 8*ρ)
    (fun b e c d => (part_bounds p hr hp hs T ht b e c d).1) a

#print axioms adj_read
#print axioms adj_cost

end
end YMCS.Torus.WilsonFree.Gram
