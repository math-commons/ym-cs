import PureShift
import CoprimeBlocks

/-! A second period from limits for two separate families of pure refinements.
The two limits and the two sequences of approximations may be unrelated.
Only the sampled bare observable must be identical. -/
namespace YMCS.Torus.Refinements
open Filter
open scoped Topology
variable {I X : Type*} [MetricSpace X] (node : I → ℝ × X)
variable {p q : ℝ} {x : X} {f : I → ℂ} {F G : ℝ → ℂ}

theorem other_period (av : Available node x) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ s, Tendsto f (ray node p 0 x s) (𝓝 (F s)))
    (g : ∀ s, Tendsto f (ray node q 0 x s) (𝓝 (G s))) :
    Function.Periodic F q := by
  intro s
  rw [eq_comm]
  apply dist_le_zero.mp
  by_contra! pos
  let δ := dist (F s) (F (s+q)) / 3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨r,hr,B,u⟩ := shift_window node hq g hd
  obtain ⟨t,ht,N,v⟩ := local_control node h s hd
  obtain ⟨w,hw,M,b⟩ := local_control node h (s+q) hd
  have big : Tendsto (fun n : ℕ => s + n*p) atTop atTop :=
    tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  obtain ⟨n,hn,deep,⟨i,di,ei⟩,j,dj,ej⟩ :=
    ((eventually_ge_atTop (max N M)).and ((big.eventually (eventually_ge_atTop B)).and
      ((regular_samples node av hp s (lt_min hr ht)).and
        (regular_samples node av hp (s+q) (lt_min hr hw))))).exists
  have a := v n ((le_max_left _ _).trans hn) s (by simpa) i (lt_min_iff.mp di).2 (.inl ei)
  have c := b n ((le_max_right _ _).trans hn) (s+q) (by simpa) j (lt_min_iff.mp dj).2 (.inl ej)
  have e := u i j (lt_min_iff.mp di).1 (lt_min_iff.mp dj).1 (ei.symm ▸ deep)
    (by rw [ei,ej]; ring)
  rw [dist_comm (f i)] at a
  have tri := dist_triangle (F s) (f i) (F (s+q))
  have trj := dist_triangle (f i) (f j) (F (s+q))
  unfold δ at a c e
  linarith

/-- Convert two pure-family limits into the limit on all spacings.
There is no required agreement of limits or mixed-history hypothesis. -/
theorem pure_limits (pos : ∀ i, 0 < (node i).1) (av : Available node x)
    (hp : 0 < p) (hq : 0 < q) (hi : Irrational (p/q))
    (h : ∀ s, Tendsto f (ray node p 0 x s) (𝓝 (F s)))
    (g : ∀ s, Tendsto f (ray node q 0 x s) (𝓝 (G s))) :
    Tendsto f (approach node x) (𝓝 (F 0)) := by
  have shift := other_period node av hp hq h g
  apply arbitrary node pos av hp hi
  intro s
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨r,hr,N,v⟩ := local_control node h s he
  obtain ⟨t,ht,M,w⟩ := local_control node h (s+q) he
  rw [shift s] at w
  refine ⟨min r t,lt_min hr ht,max N M,?_⟩
  intro n hn y hy i d ph
  rcases ph with a|a
  · exact v n ((le_max_left _ _).trans hn) y (lt_min_iff.mp hy).1 i (lt_min_iff.mp d).1 (.inl a)
  · exact w n ((le_max_right _ _).trans hn) (y+q)
      (by rw [dist_add_right]; exact (lt_min_iff.mp hy).2) i (lt_min_iff.mp d).2 (.inl a)

end YMCS.Torus.Refinements
