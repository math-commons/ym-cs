import AllocateSeries

namespace YMCS.OutputRow
open Finset Real Occurrence OccurrenceRange Masked RootSplit CountableRows Vertices
open MeasureTheory Activities RootError LocalRoot
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
open scoped Classical
noncomputable section

variable {α J Y : Type*}

variable {ι E : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [DecidableEq Y] [PseudoMetricSpace Y] [Finite Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E)
    [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) (γ : α → J →₀ ℕ) {v v' : α → ℂ} {D : α → ℝ}
    {σ ν ε r : ℝ} {p : ι → Y} {L : α → Finset Y} {q : J → Y}

variable (uses : ∀ i, ∀ j ∈ (γ i).support, q j ∈ L i)

include dim row slack uses

theorem difference (x : ι) (G : LocalRoot.Geometry V.S p L x v v' D r)
    (H : Change v v' D (σ+ν) ε) (hs : 0 ≤ σ) (hn : 0 ≤ ν) :
    cost (w q hs {p x}) (output V P μ γ v x - output V P μ γ v' x) ≤
      ε * exp (-(ν*r))*(P.t/P.u)^2 := by
  obtain ⟨a,b,_⟩ := LocalRoot.bound V P μ dim row slack x G H hs hn
  obtain ⟨hv,hv'⟩ := disk H (add_nonneg hs hn) G.nn
  have s := (builds V P μ dim row slack γ hv x).sub (builds V P μ dim row slack γ hv' x)
  refine (sumLimit _ s a.hasSum (fun _ => by positivity) ?_).trans b
  intro m
  simp only [term,atom_diff]
  rw [atomCost,mul_comm]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs))
    (norm_nonneg _)
  simpa [positions] using Background.diameter γ uses p x m

theorem price (x : ι) (hs : 0 ≤ σ) (nn : ∀ i, 0 ≤ D i)
    (inc : ∀ i, ∀ j ∈ V.S i, p j ∈ L i)
    (diam : ∀ i, ∀ a ∈ L i, ∀ z ∈ L i, dist a z ≤ D i)
    (hv : ∀ i, ‖v i‖ * exp (σ * D i) ≤ 1) :
    cost (w q hs {p x}) (output V P μ γ v x) ≤ (P.t/P.u)^2 := by
  have h : Change v (fun _ => 0) D (σ+0) 1 :=
    ⟨zero_le_one,by simpa,fun i _ => ⟨rfl,by simpa using hv i⟩⟩
  have g : LocalRoot.Geometry V.S p L x v (fun _ => 0) D 0 :=
    ⟨nn,inc,diam,fun i _ => Or.inl (nn i)⟩
  have zero : output V P μ γ (fun _ => 0) x = 0 := by
    unfold output
    rw [show term V P μ γ x (fun _ => 0) = 0 from ?_]
    · simp
    funext m
    rw [Pi.zero_apply,term,at_zero]
    rw [atom,AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero]
  simpa only [zero,sub_zero,zero_mul,neg_zero,exp_zero,one_mul] using
    difference V P μ dim row slack γ uses x g h hs le_rfl

end
end YMCS.OutputRow
