import WilsonRationals
/-!
# Extension to all interior real times by the two-sided finite secant estimate
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}


lemma real_convergence {S : ℕ → ℕ} {v : ℕ → ℤ → ℝ}
    (p : Ready θ S v atTop) (k : DenseData S v) (h : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ z : ℝ, Tendsto (fun i => v i (slotAt S t i)) atTop (𝓝 z) := by
  obtain ⟨d,l,r⟩ := padding h
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε e
  have w : 0 < ε/3 := by positivity
  obtain ⟨m,g,u⟩ := select_m (modulus θ (pad t)) w
  have b : t < min 1 (t + pad t/m) := lt_min h.2 (lt_add_of_pos_right _ (by positivity))
  obtain ⟨q,s,a⟩ := exists_rat_btwn b
  obtain ⟨c,j⟩ := lt_min_iff.mp a
  obtain ⟨z,f⟩ := k q ⟨h.1.trans s,c⟩
  have price : |(q:ℝ)-t| < pad t/m := by
    rw [abs_of_pos (sub_pos.mpr s)]
    linarith only [j]
  have prox := p.slab (p.samples t) (p.samples q) d l r m g price
  obtain ⟨n₀,H⟩ := eventually_atTop.mp prox
  obtain ⟨n₁,Q⟩ := Metric.cauchySeq_iff.mp f.cauchySeq _ w
  refine ⟨max n₀ n₁,fun i y j z => ?_⟩
  have e₁ := Q i ((le_max_right _ _).trans y) j ((le_max_right _ _).trans z)
  have e₂ := (H i ((le_max_left _ _).trans y)).trans_lt u
  have e₃ := (H j ((le_max_left _ _).trans z)).trans_lt u
  rw [← Real.dist_eq] at e₂ e₃
  rw [dist_comm] at e₂
  linarith only [e₁,e₂,e₃,
    dist_triangle (v i (slotAt S t i)) (v i (slotAt S q i)) (v j (slotAt S t j)),
    dist_triangle (v i (slotAt S q i)) (v j (slotAt S q j)) (v j (slotAt S t j))]

def Represents (S : I → ℕ) (v : I → ℤ → ℝ) (f : Filter I) (G : ℝ → ℝ) :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ x : I → ℤ,
    Near S f x t → Tendsto (fun i => v i (x i)) f (𝓝 (G t))

theorem extension {S : ℕ → ℕ} {v : ℕ → ℤ → ℝ}
    (p : Ready θ S v atTop) (k : DenseData S v) :
    ∃ G, Represents S v atTop G := by
  have all (t : ℝ) : ∃ y : ℝ, t ∈ Set.Ioo (0:ℝ) 1 →
      Tendsto (fun i => v i (slotAt S t i)) atTop (𝓝 y) := by
    by_cases h : t ∈ Set.Ioo (0:ℝ) 1
    · obtain ⟨z,a⟩ := real_convergence p k h
      exact ⟨z,fun _ => a⟩
    exact ⟨0,fun r => (h r).elim⟩
  choose G q using all
  refine ⟨G,?_⟩
  intro t h x a
  have z := (p.equal_limit (p.samples t) a h).add (q t h)
  simpa only [sub_add_cancel,zero_add] using z

#print axioms real_convergence
#print axioms Represents
#print axioms extension
end YMCS.Torus.WilsonLoop.Profile
