import Background

/-!
# Analytic comparison of exact deletion terms on each background

The changed part can be represented by a new alphabet. Only the
physical values are prescribed, including each subset of high links.
-/

namespace YMCS.TaylorLog
open Finset Occurrence RootSplit Masked CountableRows Vertices MeasureTheory
open AbsoluteSeries Evaluation RootError
noncomputable section

variable {ι α J E Y : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (a : α → J →₀ ℕ) (x : ι)

def decorate (u : J → ℂ) (v : α → ℂ) := fun i => power u (a i) * v i

def value (u : J → ℂ) (v : α → ℂ) :=
  part (parts V P μ (decorate a u v)) x

omit [DecidableEq α] [Countable α] [BorelSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem term (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (v : α → ℂ) (m : α →₀ ℕ) :
    piece V P μ x (decorate a u v) m = power u (Background.total a m) * piece V P μ x v m := by
  have e : power (decorate a u v) m = power u (Background.total a m) * power v m :=
    Background.evaluate a u hu v m
  simp only [piece,values,e,mul_assoc,mul_div_assoc]

include dim row slack
variable {v w : α → ℂ}

omit [DecidableEq α] in
theorem pieces (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    HasSum (fun m => power u (Background.total a m) * piece V P μ x v m)
      (value V P μ a x u v) := by
  have d : ∀ i, ‖decorate a u v i‖ ≤ 1 := fun i =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((character u hu).le (a i)) (norm_nonneg _) (hv i))
  exact (formula V P μ dim row slack (decorate a u v) d x).congr_fun (fun m => (term V P μ a x u hu v m).symm)

variable [PseudoMetricSpace Y] [Finite Y] [DecidableEq Y]
    {D : α → ℝ} {σ ν ε r : ℝ} {p : ι → Y} {L : α → Finset Y} {s : J → Y}

theorem difference (G : LocalRoot.Geometry V.S p L x v w D r) (H : Change v w D (σ+ν) ε)
    (hs : 0 ≤ σ) (hn : 0 ≤ ν) (inc : ∀ i, ∀ j ∈ (a i).support, s j ∈ L i) :
    ∃ z : A (J →₀ ℕ), SpatialCost.cost ((SpatialCost.actual p s hs).edge x x) z ≤
      ε * Real.exp (-(ν*r))*(P.t/P.u)^2 ∧
      ∀ u : J → ℂ, ∀ hu : ∀ j, ‖u j‖ ≤ 1, test (character u hu) z =
        value V P μ a x u v - value V P μ a x u w := by
  obtain ⟨sc,hc,_⟩ := LocalRoot.bound V P μ dim row slack x G H hs hn
  obtain ⟨z,hz,kz⟩ := Background.group a inc p x hs
    (fun m => piece V P μ x v m - piece V P μ x w m) sc.hasSum
  refine ⟨z,hz.trans hc,?_⟩
  intro u hu
  obtain ⟨hv,hw⟩ := RootError.disk H (add_nonneg hs hn) G.nn
  exact (kz u hu).unique (((pieces V P μ dim row slack a x u hu hv).sub
    (pieces V P μ dim row slack a x u hu hw)).congr_fun (fun m => mul_sub _ _ _))

end
end YMCS.TaylorLog
