import TailRead

open Filter Finset Topology
open scoped Classical
namespace YMCS.ClassicalTail
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation Degrees ImplicitRows
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {d K C ρ ε : ℝ}


variable {D : ℝ}

structure Ready (C D K ρ : ℝ) : Prop where
  positive : 0 < ρ
  base : 0 < C
  charge : 0 ≤ D
  initial : 2*C ≤ K
  room : 2*(C*ρ) ≤ 1/8
  force : D*(K*ρ^3) ≤ C*ρ
  feedback : (16*C+4)*(C*ρ)*D ≤ 1/4

theorem tune (b : 0 < C) (a : 0 ≤ D) (k : 2*C ≤ K) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Ready C D K ρ := by
  have q : ∀ᶠ ρ : ℝ in 𝓝 0, 2*(C*ρ) < 1/8 ∧ D*K*ρ^2 < C ∧
      (16*C+4)*(C*ρ)*D < 1/4 := by
    have f (G : ℝ → ℝ) (t : Continuous G) {c : ℝ} (h : G 0 < c) :
        ∀ᶠ ρ in 𝓝 0, G ρ < c := (t.tendsto _).eventually (gt_mem_nhds h)
    exact (f _ (by fun_prop) (by norm_num)).and
      ((f _ (by fun_prop) (by simpa)).and (f _ (by fun_prop) (by norm_num)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds q,self_mem_nhdsWithin] with ρ h p
  have x : 0 < ρ := p
  refine ⟨x,b,a,k,h.1.le,?_,h.2.2.le⟩
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h.2.1.le x.le)

lemma Ready.cost (g : Ready C D K ρ) :
    C*ρ^3 + (16*C+4)*(C*ρ)*(D*(K*ρ^3)) + K*ρ^3/4 ≤ K*ρ^3 := by
  have k : 0 ≤ K := by linarith [g.initial,g.base]
  have e := g.positive
  have z := mul_le_mul_of_nonneg_right g.feedback (by positivity : 0 ≤ K*ρ^3)
  have y := mul_le_mul_of_nonneg_right g.initial (by positivity : 0 ≤ ρ^3)
  linarith

end
end YMCS.ClassicalTail
