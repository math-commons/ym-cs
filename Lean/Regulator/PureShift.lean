import TorusRefinements

/-! A second period from limits for two separate families of pure refinements.
The two limits and the two sequences of approximations may be unrelated.
Only the sampled bare observable must be identical. -/
namespace YMCS.Torus.Refinements
open Filter
open scoped Topology
variable {I X : Type*} [MetricSpace X] (node : I → ℝ × X)
variable {p q : ℝ} {x : X} {f : I → ℂ} {F G : ℝ → ℂ}

/-- Same log phase modulo q, consecutive depths, and potentially different sites.
Only closeness of the two physical data to the target is required. -/
theorem shift_window (hq : 0 < q)
    (g : ∀ s, Tendsto f (ray node q 0 x s) (𝓝 (G s))) {ε : ℝ} (he : 0 < ε) :
    ∃ r > (0:ℝ), ∃ B : ℝ, ∀ i j, dist (node i) (0,x) < r →
      dist (node j) (0,x) < r → B ≤ -Real.log (node i).1 →
      -Real.log (node j).1 = -Real.log (node i).1 + q → dist (f i) (f j) < ε := by
  let P := fun U : Set ℝ => ∃ r > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ U, ∀ i j,
    dist (node i) (0,x) < r → dist (node j) (0,x) < r →
    -Real.log (node i).1 = y + n*q → -Real.log (node j).1 = y + (n+1:ℕ)*q →
    dist (f i) (f j) < ε
  have cover : P (Set.Icc 0 q) := by
    refine isCompact_Icc.induction_on (p := P) ⟨1,one_pos,0,by simp⟩ ?_ ?_ ?_
    · rintro S T sub ⟨r,hr,N,k⟩
      exact ⟨r,hr,N,fun n hn y hy => k n hn y (sub hy)⟩
    · rintro S T ⟨r,hr,N,k⟩ ⟨t,ht,M,a⟩
      refine ⟨min r t,lt_min hr ht,max N M,?_⟩
      intro n hn y hy i j d e
      rcases hy with b|b
      · exact k n ((le_max_left _ _).trans hn) y b i j (lt_min_iff.mp d).1 (lt_min_iff.mp e).1
      · exact a n ((le_max_right _ _).trans hn) y b i j (lt_min_iff.mp d).2 (lt_min_iff.mp e).2
    intro s _
    obtain ⟨r,hr,N,k⟩ := local_control node g s (half_pos he)
    refine ⟨Metric.ball s r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),r,hr,N,?_⟩
    intro n hn y hy i j d e u v
    have a := k n hn y hy i d (.inl u)
    have b := k (n+1) (by omega) y hy j e (.inl v)
    rw [dist_comm] at b
    exact (dist_triangle _ (G s) _).trans_lt ((add_lt_add a b).trans_eq (add_halves ε))
  obtain ⟨r,hr,N,k⟩ := cover
  refine ⟨r,hr,N*q,?_⟩
  intro i j d e h w
  let z := -Real.log (node i).1
  let n := ⌊z/q⌋₊
  have hdiv : (N:ℝ) ≤ z/q := (le_div_iff₀ hq).mpr h
  have hn : N ≤ n := Nat.le_floor hdiv
  have lo : (n:ℝ)*q ≤ z := (le_div_iff₀ hq).mp (Nat.floor_le ((Nat.cast_nonneg _).trans hdiv))
  have hi : z < ((n:ℝ)+1)*q := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)
  refine k n hn (z - (n:ℝ)*q) ⟨by linarith,by linarith⟩ i j d e (sub_add_cancel _ _).symm ?_
  rw [w]
  change z + q = _
  push_cast
  ring

theorem regular_samples (av : Available node x) (hp : 0 < p)
    (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∃ i, dist (node i) (0,x) < r ∧
      -Real.log (node i).1 = s + n*p := by
  have big : Tendsto (fun n : ℕ => s + n*p) atTop atTop :=
    tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  have small : Tendsto (fun n : ℕ => Real.exp (-(s + n*p))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp big),Eventually.of_forall fun _ => Real.exp_pos _⟩
  filter_upwards [small.eventually (av r hr)] with n w
  obtain ⟨i,e,d⟩ := w
  exact ⟨i,d,by rw [e,Real.log_exp,neg_neg]⟩

end YMCS.Torus.Refinements
