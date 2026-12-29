import TorusMesh
namespace YMCS.Torus
noncomputable section
open Filter
open scoped Topology
variable {I X : Type*} [MetricSpace X] (node : I → ℝ × X)

/-! Remove the choice of spacing for genuinely moving sites and periods.
s is the log inverse starting scale, p the log ordinary dilation, q the
log exceptional first factor. Both readings of the same mesh use exactly
the original node and observable. -/

namespace Refinements

def Phase (p q s : ℝ) (n : ℕ) (i : I) :=
  -Real.log (node i).1 = s + n*p ∨ -Real.log (node i).1 = (s+q) + n*p

def Window (p q : ℝ) (x : X) (s : ℝ) (B : Set I) :=
  ∃ r > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ y : ℝ, dist y s < r → ∀ i,
    dist (node i) (0,x) < r → Phase node p q y n i → i ∈ B

def ray (p q : ℝ) (x : X) (s : ℝ) : Filter I where
  sets := {B | Window node p q x s B}
  univ_sets := ⟨1,one_pos,0,by simp⟩
  sets_of_superset := by
    rintro B C ⟨r,hr,N,h⟩ hbc
    exact ⟨r,hr,N,fun n hn y hy i hi e => hbc (h n hn y hy i hi e)⟩
  inter_sets := by
    rintro B C ⟨r,hr,N,h⟩ ⟨t,ht,M,g⟩
    refine ⟨min r t,lt_min hr ht,max N M,?_⟩
    intro n hn y hy i hi e
    exact ⟨h n ((le_max_left _ _).trans hn) y (lt_min_iff.mp hy).1 i (lt_min_iff.mp hi).1 e,
           g n ((le_max_right _ _).trans hn) y (lt_min_iff.mp hy).2 i (lt_min_iff.mp hi).2 e⟩

theorem finer (p q : ℝ) (x : X) (s : ℝ) : ray node p q x s ≤ approach node x := by
  apply map_le_iff_le_comap.mp
  change Tendsto node _ (𝓝 (0,x))
  refine Metric.tendsto_nhds.mpr (fun ε h => ?_)
  exact ⟨ε,h,0,fun _ _ _ _ _ e _ => e⟩

def Available (x : X) := ∀ ε > (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
  ∃ i, (node i).1 = a ∧ dist (node i) (0,x) < ε

variable {p q : ℝ} {x : X}

theorem sample_ray (avail : Available node x) (hp : 0 < p) (s : ℝ)
    (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ n ≥ N, ∃ i, dist (node i) (0,x) < r ∧ -Real.log (node i).1 = s + n*p := by
  have big : Tendsto (fun n : ℕ => s + n*p) atTop atTop :=
    tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  have small : Tendsto (fun n : ℕ => Real.exp (-(s + n*p))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp big),Eventually.of_forall fun _ => Real.exp_pos _⟩
  obtain ⟨n,hn,i,eq,d⟩ := ((eventually_ge_atTop N).and (small.eventually (avail r hr))).exists
  exact ⟨n,hn,i,d,by rw [eq,Real.log_exp,neg_neg]⟩

theorem nonempty (avail : Available node x) (hp : 0 < p) (q s : ℝ) :
    (ray node p q x s).NeBot := by
  apply Filter.neBot_iff.mpr
  intro e
  have h : (∅ : Set I) ∈ ray node p q x s := e.symm ▸ mem_bot
  obtain ⟨r,hr,N,sub⟩ := h
  obtain ⟨n,hn,i,d,v⟩ := sample_ray node avail hp s N hr
  exact sub n hn s (by simpa) i d (.inl v)

variable {f : I → ℂ} {F : ℝ → ℂ}

/-- This is local uniformity in the scale and the location simultaneously.
The choice of first factor is allowed to depend on the index. -/
theorem local_control (h : ∀ s, Tendsto f (ray node p q x s) (𝓝 (F s)))
    (s : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ y : ℝ, dist y s < r → ∀ i,
      dist (node i) (0,x) < r → Phase node p q y n i → dist (f i) (F s) < ε :=
  Metric.tendsto_nhds.mp (h s) ε he

theorem continuous (avail : Available node x) (hp : 0 < p)
    (h : ∀ s, Tendsto f (ray node p q x s) (𝓝 (F s))) : Continuous F := by
  refine Metric.continuous_iff.mpr ?_
  intro s ε he
  obtain ⟨r,hr,N,sub⟩ := local_control node h s (half_pos he)
  refine ⟨r,hr,?_⟩
  intro y hy
  obtain ⟨t,ht,M,close⟩ := local_control node h y (half_pos he)
  obtain ⟨n,hn,i,d,v⟩ := sample_ray node avail hp y (max N M) (lt_min hr ht)
  have a := sub n ((le_max_left _ _).trans hn) y hy i (lt_min_iff.mp d).1 (.inl v)
  have b := close n ((le_max_right _ _).trans hn) y (by simpa) i (lt_min_iff.mp d).2 (.inl v)
  rw [dist_comm] at b
  exact (dist_triangle _ (f i) _).trans_lt ((add_lt_add b a).trans_eq (add_halves _))

theorem periodic (avail : Available node x) (hp : 0 < p)
    (h : ∀ s, Tendsto f (ray node p q x s) (𝓝 (F s))) {t : ℝ} (ht : t=p ∨ t=q) :
    Function.Periodic F t := by
  intro s
  apply dist_le_zero.mp
  by_contra! pos
  obtain ⟨r,hr,N,sub⟩ := local_control node h (s+t) (half_pos pos)
  obtain ⟨w,hw,M,close⟩ := local_control node h s (half_pos pos)
  obtain ⟨n,hn,i,d,v⟩ := sample_ray node avail hp (s+t) (max N M) (lt_min hr hw)
  have a := sub n ((le_max_left _ _).trans hn) (s+t) (by simpa) i (lt_min_iff.mp d).1 (.inl v)
  have b : dist (f i) (F s) < dist (F (s+t)) (F s)/2 := by
    have m := (le_max_right _ _).trans hn
    rcases ht with rfl | rfl
    · apply close (n+1) (by omega) s (by simpa) i (lt_min_iff.mp d).2
      exact .inl (by rw [v]; push_cast; ring)
    · exact close n m s (by simpa) i (lt_min_iff.mp d).2 (.inr v)
  rw [dist_comm (f i)] at a
  exact (lt_irrefl _ ((dist_triangle _ (f i) _).trans_lt ((add_lt_add a b).trans_eq
    (add_halves _))))

theorem arbitrary (pos : ∀ i, 0 < (node i).1) (avail : Available node x) (hp : 0 < p) (hi : Irrational (p/q))
    (h : ∀ s, Tendsto f (ray node p q x s) (𝓝 (F s))) :
    Tendsto f (approach node x) (𝓝 (F 0)) := by
  have eq := FixedGrid.two_periods hi (continuous node avail hp h)
    (periodic node avail hp h (.inl rfl)) (periodic node avail hp h (.inr rfl))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let P := fun U : Set ℝ => ∃ r > (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ U, ∀ i,
      dist (node i) (0,x) < r → -Real.log (node i).1 = y + n*p → dist (f i) (F 0) < ε
  have cover : P (Set.Icc 0 p) := by
    refine isCompact_Icc.induction_on (p := P) ⟨1,one_pos,0,by simp⟩ ?_ ?_ ?_
    · rintro S T sub ⟨r,hr,N,k⟩
      exact ⟨r,hr,N,fun n hn y hy => k n hn y (sub hy)⟩
    · rintro S T ⟨r,hr,N,k⟩ ⟨t,ht,M,g⟩
      refine ⟨min r t,lt_min hr ht,max N M,?_⟩
      intro n hn y hy i d z
      rcases hy with a|a
      · exact k n ((le_max_left _ _).trans hn) y a i (lt_min_iff.mp d).1 z
      · exact g n ((le_max_right _ _).trans hn) y a i (lt_min_iff.mp d).2 z
    intro s _
    obtain ⟨r,hr,N,k⟩ := local_control node h s he
    rw [eq s 0] at k
    exact ⟨Metric.ball s r,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),
      r,hr,N,fun n hn y hy i d z => k n hn y hy i d (.inl z)⟩
  obtain ⟨r,hr,N,k⟩ := cover
  have src : Tendsto node (approach node x) (𝓝 (0,x)) := tendsto_comap
  have a : Tendsto (fun i => (node i).1) (approach node x) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨src.fst_nhds,
      Eventually.of_forall pos⟩
  have deep := (tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp a)).eventually (eventually_ge_atTop ((N:ℝ)*p))
  have close := src.eventually
    (Metric.ball_mem_nhds _ hr)
  filter_upwards [deep,close] with i l d
  let z := -Real.log (node i).1
  change (N:ℝ)*p ≤ z at l
  let n := ⌊z/p⌋₊
  have hdiv := (le_div_iff₀ hp).mpr l
  have hn : N ≤ n := Nat.le_floor hdiv
  have lo : (n:ℝ)*p ≤ z := (le_div_iff₀ hp).mp (Nat.floor_le
    ((Nat.cast_nonneg _).trans hdiv))
  have hi' : z < ((n:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  exact k n hn (z - (n:ℝ)*p) ⟨by linarith,by linarith⟩ i d (sub_add_cancel _ _).symm

variable {R : ℝ}

theorem thermal_available (hR : 0 < R) (L : Period) (hl : L ∈ sizes) :
    Available (thermalNode (R := R)) L := by
  intro ε he
  filter_upwards [sampling_at hR hl he] with a h
  obtain ⟨r,ar,ae,b,_⟩ := h
  refine ⟨r,ar,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt ((abs_of_pos r.pos).trans_lt ae) b

theorem field_available (hR : 0 < R) {n : ℕ} (X : Samples n) (hx : X ∈ separated n) :
    Available (fieldNode (R := R)) X := by
  intro ε he
  filter_upwards [sampling_at hR (show X.1 ∈ sizes from hx.1) he] with a h
  obtain ⟨r,ar,ae,b,m⟩ := h
  choose p hp using fun j i => coordinate (X.2 j i) (r.sides i) (m i)
  let o : Observation R n := ⟨r,p,fun j i => ⌊X.2 j i⌋⟩
  refine ⟨o,ar,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,sub_zero,Prod.dist_eq]
  refine max_lt ((abs_of_pos r.pos).trans_lt ae) (max_lt b ?_)
  refine (dist_pi_lt_iff he).mpr (fun j => (dist_pi_lt_iff he).mpr (fun i => ?_))
  rw [Real.dist_eq]
  exact hp j i

end Refinements
open Refinements

/-- Conditional qualitative theorem. It suffices to supply returns on
geometric spacings with and without the one odd step, jointly as the
initial scale tends to each positive value and lattice data move.
The pressure pair and field approximations are required after the
continuation in periods. There is no uniform rate in the initial scale. -/
theorem refinement_limit {R g₂ : ℝ} {k : ℤ} (hR : 0 < R) (hg : 0 < g₂)
    {l m : ℕ} (hl : 1 < l) (hm : 1 < m) (even : Even l) (odd : Odd m)
    (h : PositiveTrace k)
    (traces : ∀ L ∈ sizes, ∀ s, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ j, Nonempty (Pressure.Pair (ray (thermalNode (R := R)) (Real.log l) (Real.log m) L s)
        (physicalLog g₂ k) (referenceLog g₂ k) volumeRatio (δ j)))
    (fields : ∀ n (p : Fin n → Label), ∀ X ∈ separated n, ∀ s,
      ∃ (v : ℕ → Observation R n → ℂ) (w : ℕ → ℂ) (δ : ℕ → ℝ),
        Tendsto δ atTop (𝓝 0) ∧
        (∀ᶠ j in atTop, ∀ᶠ o in ray fieldNode (Real.log l) (Real.log m) X s, dist (reading g₂ k p o) (v j o) ≤ δ j) ∧
        (∀ᶠ j in atTop, Tendsto (v j) (ray fieldNode (Real.log l) (Real.log m) X s) (𝓝 (w j)))) :
    FixedTorusLimit g₂ k R := by
  classical
  let b := Real.log l
  let c := Real.log m
  have pos : 0 < b := Real.log_pos (by exact_mod_cast hl)
  have ind : Irrational (b/c) := FixedGrid.irrational_log_ratio hl hm even odd
  refine ⟨h,?_,?_⟩
  · have each (L) : ∃ z : ℝ, L ∈ sizes → 0 < z ∧
        Tendsto (partition g₂ k) (approach (thermalNode (R := R)) L) (𝓝 (z:ℂ)) := by
      by_cases hL : L ∈ sizes
      · have av := thermal_available hR L hL
        have raywise (s) : ∃ z : ℝ, 0 < z ∧
            Tendsto (partition g₂ k) (ray (thermalNode (R := R)) b c L s) (𝓝 (z:ℂ)) := by
          letI := Refinements.nonempty _ av pos c s
          exact partition_convergence (F := ray (thermalNode (R := R)) b c L s)
            (fun r => r) h hg
            ⟨⟨_, (relative_volume hR L).mono_left (finer _ _ _ _ _)⟩,traces L hL s⟩
        choose z hz using raywise
        exact ⟨z 0,fun _ => ⟨(hz 0).1,Refinements.arbitrary _ (fun r => r.pos) av pos ind
          (F := fun s => z s) (fun s => (hz s).2)⟩⟩
      exact ⟨1,fun hs => False.elim (hL hs)⟩
    choose z hz using each
    have joint : ∀ L ∈ sizes, (approach (thermalNode (R := R)) L).NeBot ∧
        Tendsto (partition g₂ k) (approach (thermalNode (R := R)) L) (𝓝 (z L : ℂ)) :=
      fun L hL => ⟨thermal_samples hR L hL,(hz L hL).2⟩
    exact ⟨fun L => (z L:ℂ), ⟨continuous_returns _ _ _ _ joint,joint⟩,
      fun L hL => ⟨Complex.ofReal_im _,(hz L hL).1⟩⟩
  intro n p
  have each (X : Samples n) : ∃ z : ℂ, X ∈ separated n →
      Tendsto (reading g₂ k p) (approach (fieldNode (R := R)) X) (𝓝 z) := by
    by_cases hx : X ∈ separated n
    · have av := field_available hR X hx
      have raywise (s) : ∃ z : ℂ,
          Tendsto (reading g₂ k p) (ray (fieldNode (R := R)) b c X s) (𝓝 z) := by
        letI := Refinements.nonempty _ av pos c s
        obtain ⟨v,w,δ,hd,he,ht⟩ := fields n p X hx s
        have small : Tendsto (fun j => δ j + 1/((j:ℝ)+1)) atTop (𝓝 0) := by
          simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
        obtain ⟨z,_,hz⟩ := FixedGrid.fixed_grid_limit small (FixedGrid.from_reduced he ht)
        exact ⟨z,hz⟩
      choose z hz using raywise
      exact ⟨z 0,fun _ => Refinements.arbitrary _ (fun o => o.grid.pos) av pos ind hz⟩
    exact ⟨0,fun hs => False.elim (hx hs)⟩
  choose z hz using each
  have joint : ∀ X ∈ separated n, (approach (fieldNode (R := R)) X).NeBot ∧
      Tendsto (reading g₂ k p) (approach (fieldNode (R := R)) X) (𝓝 (z X)) :=
    fun X hx => ⟨field_samples hR X hx,hz X hx⟩
  exact ⟨z,continuous_returns _ _ _ _ joint,joint⟩

end
end YMCS.Torus
