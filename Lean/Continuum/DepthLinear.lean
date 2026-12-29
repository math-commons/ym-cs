import DepthSelection

/-! Cost and invariance for finite complex combinations. -/
set_option autoImplicit false
namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

open Filter Topology
variable {H M : Shape} {s ρ K L : ℝ} {hs : 0 < s} {x y : Family H}

theorem complex_entry {I : Type} [AddCommMonoid I] (m : I) (c : ℂ) (x : A I) :
    entry m (c • x) = c • entry m x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((AbsoluteSeries.continuous m).comp (continuous_id.const_smul c :
      Continuous (fun z : A I => c • z))) ((AbsoluteSeries.continuous m).const_smul c)
  | ih x =>
    rw [← UniformSpace.Completion.coe_smul,AbsoluteSeries.read,AbsoluteSeries.read]
    rfl

lemma complex_cost {I : Type} [AddCommMonoid I] (w : Weight I) (c : ℂ) (x : A I) :
    cost w (c • x) = ‖c‖ * cost w x := by
  unfold cost
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [complex_entry,norm_smul,mul_left_comm]

lemma complex_value (c : ℂ) (f : Series (Letter H)) (u : RealAngles H) :
    Scalar.value (c • f) u = c * Scalar.value f u := by
  unfold Scalar.value
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [complex_entry,smul_eq_mul,mul_assoc]

lemma Invariant.restrict {D G : Domain H} (a : Invariant D ρ x) (b : G.carrier ⊆ D.carrier) :
    Invariant G ρ x := by
  rintro u w ⟨c,d,g,V,e,f,i,j⟩
  exact a u w ⟨c,d,g,V,b e,b f,i,j⟩

lemma RealStored.weaken (a : RealStored hs ρ K x) (u : K ≤ L) : RealStored hs ρ L x :=
  ⟨⟨fits_weaken (hs := hs) a.1.1 u,a.1.2⟩,a.2⟩

lemma RealStored.add (a : RealStored hs ρ K x) (b : RealStored hs ρ L y) :
    RealStored hs ρ (K+L) (x+y) := by
  obtain ⟨D,h⟩ := a.2
  obtain ⟨E,g⟩ := b.2
  let B : Domain H := ⟨D.carrier ∩ E.carrier,inter_mem D.near E.near⟩
  have r : Invariant B ρ (x+y) := (h.restrict Set.inter_subset_left).more
    (g.restrict Set.inter_subset_right)
  refine ⟨⟨fits_plus (hs := hs) a.1.1 b.1.1,?_,r.germ⟩,B,r⟩
  intro i
  have h₀ : Scalar.fitsUnit (0 : RealAngles H) := fun _ => by simp
  rw [Pi.add_apply,← Scalar.read _ _ h₀,map_add,Scalar.read,Scalar.read,a.1.2.1,b.1.2.1,add_zero]

lemma RealStored.smul (a : RealStored hs ρ K x) (c : ℂ) :
    RealStored hs ρ (‖c‖*K) (c • x) := by
  obtain ⟨D,h⟩ := a.2
  have r : Invariant D ρ (c • x) := by
    intro u v h₁ i
    rw [Pi.smul_apply,complex_value,complex_value,h _ _ h₁]
  refine ⟨⟨?_,?_,r.germ⟩,D,r⟩
  · intro i
    rw [Pi.smul_apply,complex_cost]
    exact mul_le_mul_of_nonneg_left (a.1.1 i) (norm_nonneg _)
  intro i
  rw [Pi.smul_apply,complex_value,a.1.2.1,mul_zero]

lemma RealStored.sub (a : RealStored hs ρ K x) (b : RealStored hs ρ L y) :
    RealStored hs ρ (K+L) (x-y) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_smul,← sub_eq_add_neg] using
    a.add (b.smul (-1))

lemma real_empty (hs : 0 < s) (ρ : ℝ) (M : Shape) :
    RealStored hs ρ 0 (0 : Family M) := by
  let D : Domain M := ⟨Set.univ,Filter.univ_mem⟩
  have r : Invariant D ρ (0 : Family M) := by
    intro u v q i
    rw [Pi.zero_apply,← Scalar.read _ _ q.1,← Scalar.read _ _ q.2.1,map_zero,map_zero]
  refine ⟨⟨fun i => by simp [zeroCost],?_,r.germ⟩,D,r⟩
  intro i
  rw [Pi.zero_apply,← Scalar.read _ _ (fun _ => by simp),map_zero]

end
end YMCS.AnalyticHistory
