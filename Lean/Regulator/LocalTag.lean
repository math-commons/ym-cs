import LinearTag

/-!
# Spatial and stability estimates for a transported singleton

The output is the full series of the normalized integral, including
its new scalar. One may delete all terms or only those carrying a
specified difference between two steps.
-/

namespace YMCS.LocalTag
open Vertices CountableRows Occurrence TagStep TagMoment LinearTag
open LocalRoot RootError Finset Real MeasureTheory
noncomputable section
variable {ι α τ E Y : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq τ]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [Countable α]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq α]
  [DecidableEq Y] [PseudoMetricSpace Y] (V : Input ι α E ℂ) (P : Parameters)
  (j : τ ↪ ι) (tag : α → Option τ) (μ : Measure E) [μ.IsAddHaarMeasure]
  (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
  (hit : Support V j tag) (i : τ) {v w : α → ℂ}
  {p : ι → Y} {L : α → Finset Y} {D : α → ℝ} {σ ρ ε r : ℝ}
  (G : Geometry V.S p L (j i) v w D r) (H : Change v w D (σ+ρ) ε)
  (hs : 0 ≤ σ) (hn : 0 ≤ ρ)

def series (v : α → ℂ) := one (LinearTag.count tag) (value V P j v μ i)
def moment (v : α → ℂ) :=
  ∫ X, TiltProduct.law (Conditioned.product μ (P.δ/P.t))
    (density V P tag v) X * F V P tag v i X ∂Conditioned.product μ (P.δ/P.t)

include dim row slack G H hs hn in
theorem term (m : α →₀ ℕ) :
    ‖series V P j tag μ i v m - series V P j tag μ i w m‖ *
      exp (σ * spread p L (j i) m) ≤
      ε * exp (-(ρ*r)) * ‖coeff V P μ (active j {i}) (j i) m‖ := by
  have hp := H.nn
  by_cases n : LinearTag.count tag m = 1
  · simp only [series,one,if_pos n,value]
    rw [← sub_mul,norm_mul,mul_right_comm]
    by_cases c : coeff V P μ (active j {i}) (j i) m = 0
    · rw [c,norm_zero,mul_zero,mul_zero]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases z : power v m = power w m
    · rw [z,sub_self,norm_zero,zero_mul]; positivity
    have hx := (at_tag j {i} i).mpr (mem_singleton_self _)
    obtain ⟨d,t⟩ := reach V P μ dim row slack (j i) hx G m z c
    exact reserve H hs hn m z d t
  simp only [series,one,if_neg n,sub_zero,norm_zero,zero_mul]
  positivity

include dim row slack hit G H hs hn in
theorem bound :
    let diff := fun m => series V P j tag μ i v m - series V P j tag μ i w m
    let cost := fun m => ‖diff m‖ * exp (σ * spread p L (j i) m)
    HasSum diff (moment V P tag μ i v - moment V P tag μ i w) ∧
      Summable cost ∧ (∑' m, cost m) ≤ ε * exp (-(ρ*r)) * (P.t/P.u)^2 := by
  intro diff cost
  have hx := (at_tag j {i} i).mpr (mem_singleton_self _)
  obtain ⟨s,b,_⟩ := coefficients V P μ dim row slack hx
  obtain ⟨hv,hw⟩ := disk H (add_nonneg hs hn) G.nn
  have t := term V P j tag μ dim row slack i G H hs hn
  have big := s.mul_left (ε*exp (-(ρ*r)))
  have u : Summable cost :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le) t big
  refine ⟨(first V P j tag v μ dim row slack hit hv i).sub
    (first V P j tag w μ dim row slack hit hw i),u,(u.tsum_le_tsum t big).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left b (mul_nonneg H.nn (exp_pos _).le)

omit [DecidableEq τ] [DecidableEq α] [Countable α] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
theorem zero (m : α →₀ ℕ) : series V P j tag μ i (fun _ => 0) m = 0 := by
  rcases eq_empty_or_nonempty m.support with h|⟨a,ha⟩
  · simp [series,one,LinearTag.count,h]
  have kill : power (fun _ => (0:ℂ)) m = 0 := by
    unfold power Finsupp.prod
    apply prod_eq_zero ha
    simp only [zero_pow (Finsupp.mem_support_iff.mp ha)]
  simp [series,one,value,kill]

include dim row slack hit hs in
theorem update (nn : ∀ a, 0 ≤ D a) (inc : ∀ a, ∀ k ∈ V.S a, p k ∈ L a)
    (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)
    (weight : ∀ a, ‖v a‖ * exp (σ*D a) ≤ 1) :
    let a := series V P j tag μ i v
    let cost := fun m => ‖a m‖ * exp (σ*spread p L (j i) m)
    HasSum a (moment V P tag μ i v) ∧ Summable cost ∧ (∑' m, cost m) ≤ (P.t/P.u)^2 := by
  have h : Change v (fun _ => 0) D (σ+0) 1 :=
    ⟨zero_le_one,by simpa,fun a _ => ⟨rfl,by simpa using weight a⟩⟩
  have g : Geometry V.S p L (j i) v (fun _ => 0) D 0 :=
    ⟨nn,inc,diam,fun a _ => Or.inl (nn a)⟩
  have b := bound V P j tag μ dim row slack hit i g h hs le_rfl
  have z : moment V P tag μ i (fun _ => 0) = 0 := by
    simp [moment,F,field,item]
  simpa [zero V P j tag μ i,z] using b

end
end YMCS.LocalTag
