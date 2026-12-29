import WeightedShift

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

def neighbor (i : Axis) (b : Bool) (x : Site N) :=
  if b then x - Prediction.d N i else step x i

lemma connected (i : Axis) (b : Bool) (a c : State N)
    (h : step (source b a c) i = target b a c) : c.1 = neighbor i b a.1 := by
  cases b
  · exact h.symm
  · exact eq_sub_iff_add_eq.mpr h

lemma hop_bound {F : Noise N J} {z : ℝ} (hn : 0 ≤ z) (h : NearEdge p hr F z)
    (i : Axis) (b : Bool) :
    Rows (actual site p hr) (hopShift F i b) (4 * (Real.exp r * z)) := by
  intro a
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (neighbor i b a.1)]
  · refine (sum_le_sum fun c _ => step_cost p hr hn h i b a (neighbor i b a.1,c)).trans_eq ?_
    simp [Color,Spin]
  · intro y _ e
    apply sum_eq_zero
    intro c _
    rw [hopShift,of_apply,if_neg (fun t => e (connected _ _ a (y,c) t)),zeroCost]
  · simp

def assemble (F : Noise N J) :=
  -(∑ i : Axis, (hopShift F i false + hopShift F i true))

lemma assembled {F : Noise N J} {z : ℝ} (hn : 0 ≤ z) (h : NearEdge p hr F z) :
    Rows (actual site p hr) (assemble F) (24 * Real.exp r * z) := by
  unfold assemble
  apply KernelInverse.negate
  refine KernelRows.mono (KernelRows.assemble univ _ (fun _ => 4*(Real.exp r*z) + 4*(Real.exp r*z))
    (fun i _ => KernelRows.pair (hop_bound p hr hn h i false) (hop_bound p hr hn h i true))) ?_
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

lemma hop_sub (F G : Noise N J) (i : Axis) (b : Bool) :
    hopShift (F-G) i b = hopShift F i b - hopShift G i b := by
  ext a c
  simp only [Matrix.sub_apply,hopShift,of_apply,Pi.sub_apply]
  split <;> simp [mul_sub]

lemma assemble_sub (F G : Noise N J) : assemble (F-G) = assemble F - assemble G := by
  simp only [assemble,hop_sub,sum_sub_distrib,sum_add_distrib]
  abel

def perturb (ρ : ℝ) (T : Input N J) := assemble (part T ρ)

theorem perturb_row (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4) {T : Input N J} (ht : Fits p hr T 1) :
    Rows (actual site p hr) (perturb ρ T) (192 * Real.exp r * ρ) := by
  rw [show 192 * Real.exp r * ρ = 24 * Real.exp r * (8*ρ) by ring]
  exact assembled p hr (by positivity) (fun b e c d => (part_bounds p hr hp hs T ht b e c d).1)

theorem perturb_lip (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4) {T S : Input N J} (ht : Fits p hr T 1)
    (hS : Fits p hr S (1/2)) {ε : ℝ} (he : 0 ≤ ε) (hδ : Fits p hr (S-T) ε) :
    Rows (actual site p hr) (perturb ρ S - perturb ρ T) (192 * Real.exp r * ρ * (2*ε)) := by
  rw [perturb,perturb,← assemble_sub,
    show 192 * Real.exp r * ρ * (2*ε) = 24 * Real.exp r * (8*ρ*(2*ε)) by ring]
  exact assembled p hr (by positivity) fun b e c d =>
    (part_bounds p hr hp hs T ht b e c d).2.2 S ε he hS hδ


end
end YMCS.Torus.WilsonFree
