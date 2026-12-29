import PureInputs
namespace YMCS.Torus
noncomputable section
open Filter Refinements
open scoped Topology
variable {R g₂ : ℝ} {k : ℤ}

/-- No exceptional first dilation, no quantitative stability of limits
across block sizes. The input estimates still concern the same bare
regulator and all moving physical data at a fixed log starting scale. -/
theorem pure_torus_limit (hR : 0 < R) (hg : 0 < g₂) (hit : PositiveTrace k)
    {l m : ℕ} (hl : 1 < l) (hm : 1 < m) (cop : Nat.Coprime l m)
    (a : PureReturns g₂ k R (Real.log l)) (b : PureReturns g₂ k R (Real.log m)) :
    FixedTorusLimit g₂ k R := by
  classical
  have p : 0 < Real.log (l:ℝ) := Real.log_pos (by exact_mod_cast hl)
  have q : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast hm)
  have ind := coprime_logs hl hm cop
  refine ⟨hit,?_,?_⟩
  · have each (L) : ∃ z : ℝ, L ∈ sizes → 0 < z ∧
        Tendsto (partition g₂ k) (approach (thermalNode (R := R)) L) (𝓝 (z:ℂ)) := by
      by_cases hL : L ∈ sizes
      · have av := thermal_available hR L hL
        choose z hz using a.trace_on hR hg p hit L hL
        choose w hw using b.trace_on hR hg q hit L hL
        exact ⟨z 0,fun _ => ⟨(hz 0).1,pure_limits _ (fun r => r.pos) av p q ind
          (F := fun s => z s) (G := fun s => w s) (fun s => (hz s).2) (fun s => (hw s).2)⟩⟩
      exact ⟨1,fun hs => False.elim (hL hs)⟩
    choose z hz using each
    have joint : ∀ L ∈ sizes, (approach (thermalNode (R := R)) L).NeBot ∧
        Tendsto (partition g₂ k) (approach (thermalNode (R := R)) L) (𝓝 (z L : ℂ)) :=
      fun L hL => ⟨thermal_samples hR L hL,(hz L hL).2⟩
    exact ⟨fun L => (z L:ℂ), ⟨continuous_returns _ _ _ _ joint,joint⟩,
      fun L hL => ⟨Complex.ofReal_im _,(hz L hL).1⟩⟩
  intro n u
  have each (X : Samples n) : ∃ z : ℂ, X ∈ separated n →
      Tendsto (reading g₂ k u) (approach (fieldNode (R := R)) X) (𝓝 z) := by
    by_cases hx : X ∈ separated n
    · have av := field_available hR X hx
      choose z hz using a.value_on hR p n u X hx
      choose w hw using b.value_on hR q n u X hx
      exact ⟨z 0,fun _ => pure_limits _ (fun o => o.grid.pos) av p q ind hz hw⟩
    exact ⟨0,fun hs => False.elim (hx hs)⟩
  choose z hz using each
  have joint : ∀ X ∈ separated n, (approach (fieldNode (R := R)) X).NeBot ∧
      Tendsto (reading g₂ k u) (approach (fieldNode (R := R)) X) (𝓝 (z X)) :=
    fun X hx => ⟨field_samples hR X hx,hz X hx⟩
  exact ⟨z,continuous_returns _ _ _ _ joint,joint⟩

theorem odd_torus_limit (hR : 0 < R) (hg : 0 < g₂) (hit : PositiveTrace k)
    (L : ℝ) (h : ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      PureReturns g₂ k R (Real.log l.val)) :
    FixedTorusLimit g₂ k R := by
  obtain ⟨l,m,u,v,r,s,a,b,c⟩ := odd_blocks L
  exact pure_torus_limit hR hg hit (by omega) (by omega) c (h l a u r) (h m b v s)

end
end YMCS.Torus
