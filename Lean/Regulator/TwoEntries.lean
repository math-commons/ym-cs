import FixedForces
/-! The A–S two distinguished bonds can be held outside the Cauchy
estimate. Thus at most two other probes are needed in the polydisk. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}

def entry (e c : AngleSlot M) (u : Vars M) :=
  fderiv ℝ (force B e) u (unit c)

def PairResponse (p : ℕ) (ρ δ K : ℝ) : Prop :=
  ∀ (e c : AngleSlot M) (b : ListOf M p),
    Extension ρ (K * Real.exp (-δ * span c e)) (entry B e c ∘ spreadMap b univ)

lemma force_slice (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (e c : AngleSlot M) (b : ListOf M p) :
    ∀ᶠ x in 𝓝 0, HasDerivAt (localized B e (prepend c b) 0 ∘ along x)
      ((entry B e c ∘ spreadMap b univ) x) 0 := by
  have q : Tendsto (spreadMap b univ) (𝓝 0) (𝓝 0) := by simpa using (spreadMap b univ).continuous.tendsto 0
  filter_upwards [q.eventually ((smooth_force B hb ok e).eventually (by simp))] with x dx
  have d := (dx.differentiableAt (by simp)).hasFDerivAt
  let U := spreadMap b univ x
  have f (s : ℝ) : spreadMap (prepend c b) univ (along x s) = U + s • unit c :=
    insert_probe c b x s
  have g (s : ℝ) : spreadMap (prepend c b) (univ.erase 0) (along x s) = U := by
    rw [spread_at,sum_erase_eq_sub (mem_univ _),← spread_at,f]
    simp [along,pad_zero,pulse,prepend]
  have w : HasDerivAt (fun s : ℝ => U + s • unit c) (unit c) 0 := (ray_linear _).const_add _
  have h : HasFDerivAt (force B e) (fderiv ℝ (force B e) U) (U + (0:ℝ) • unit c) := by
    rw [zero_smul,add_zero]; exact d
  refine ((h.comp_hasDerivAt 0 w).sub_const (force B e U)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => by
    simp only [localized,Function.comp_apply,Pi.sub_apply,f,g]

lemma pair_of_force (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (hr : 0 < ρ) (h : Response B (p+1) ρ δ K) :
    PairResponse B p (ρ/2) δ (2*K/(ρ/2)) := by
  intro e c b
  have q := differentiate hr (h e (prepend c b) 0) (force_slice B hb ok e c b)
  rw [← mul_assoc,mul_div_right_comm] at q
  exact q

lemma pair_smooth (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output) (e c : AngleSlot M) :
    ContDiffAt ℝ ω (entry B e c) 0 :=
  (ContinuousLinearMap.apply ℝ ℝ (unit c)).contDiff.contDiffAt.comp _
    (smooth_force B hb ok e).analyticAt.fderiv.contDiffAt

lemma pair_exact (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (b : ListOf M (p+2)) :
    derivative (β/l.val) B.output b =
      let e := b (Fin.last (p+1))
      let c := b (Fin.last p).castSucc
      let t : ListOf M p := fun i => b i.castSucc.castSucc
      iteratedFDeriv ℝ p (entry B e c ∘ spreadMap t univ) 0 pulse := by
  let e := b (Fin.last (p+1))
  let c := b (Fin.last p).castSucc
  let L := ContinuousLinearMap.apply ℝ ℝ (unit c)
  have a : ContDiffAt ℝ p (fderiv ℝ (force B e)) 0 :=
    (smooth_force B hb ok e).analyticAt.fderiv.contDiffAt
  have u : ContDiffAt ℝ p (entry B e c) 0 := (pair_smooth B hb ok e c).of_le (by simp)
  dsimp only
  rw [exact_force B hb ok b,iteratedFDeriv_succ_apply_right,right u]
  simp only [spread_single,mem_univ,ite_true]
  unfold entry
  exact (congrArg (fun T : (Fin p → Vars M) → ℝ =>
    T (fun i => unit (b i.castSucc.castSucc))) (congrArg DFunLike.coe
    (L.iteratedFDeriv_comp_left a le_rfl))).symm

lemma order_pair (i j : Fin (p+2)) (ne : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (p+2)), σ (Fin.last (p+1)) = j ∧ σ (Fin.last p).castSucc = i := by
  let a := Fin.last (p+1)
  let b := (Fin.last p).castSucc
  let t := Equiv.swap j a
  have ja : t a = j := Equiv.swap_apply_right _ _
  have nb : a ≠ b := by intro k; have v := congrArg Fin.val k; simp [a,b] at v
  have ni : a ≠ t.symm i := by
    intro k
    apply ne
    rw [← ja,k,Equiv.apply_symm_apply]
  refine ⟨(Equiv.swap (t.symm i) b).trans t,?_,?_⟩
  · change t ((Equiv.swap (t.symm i) b) a) = j
    rw [Equiv.swap_apply_of_ne_of_ne ni nb,ja]
  · change t ((Equiv.swap (t.symm i) b) b) = i
    rw [Equiv.swap_apply_right,Equiv.apply_symm_apply]

theorem pair_decay (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (hr : 0 < ρ) (h : PairResponse B p ρ δ K) :
    Decay (p+2) δ (K * (2/(ρ/(p+1:ℝ)))^p) (β/l.val) B.output := by
  intro b
  obtain ⟨i,j,ne,dist⟩ := farthest (by omega) b
  obtain ⟨σ,hj,hi⟩ := order_pair i j ne
  have perm : derivative (β/l.val) B.output (b ∘ σ) = derivative (β/l.val) B.output b :=
    (analytic ok).iteratedFDeriv_comp_perm (fun i => unit (b i)) σ
  let t : ListOf M p := fun a => b (σ a.castSucc.castSucc)
  have u : ContDiffAt ℝ p (entry B (b j) (b i) ∘ spreadMap t univ) 0 := by
    apply ContDiffAt.comp _ _ (spreadMap t univ).contDiff.contDiffAt
    rw [map_zero]; exact (pair_smooth B hb ok _ _).of_le (by simp)
  have z := h (b j) (b i) t
  have a : (p+1:ℝ)*(ρ/(p+1:ℝ)) = ρ := mul_div_cancel₀ _ (by positivity)
  change gap b i j = diameter b at dist
  have g : span (b i) (b j) = diameter b := dist
  rw [← a,g] at z
  rw [← perm,pair_exact B hb ok]
  simp only [Function.comp_apply,hj,hi]
  exact (extract u (by positivity) z).trans_eq (by ring)

def PairTest (l : ℕ+) (τ : ℝ) (p : ℕ) : Prop :=
  ∃ ρ δ K : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 ≤ K ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
    Solved τ M (β/l.val) (Schur.step l M τ C) B.output → PairResponse B p ρ δ K

lemma pair_shorten (h : PairResponse B (p+1) ρ δ K) : PairResponse B p ρ δ K := by
  intro e c b
  have q := restrict_zero (h e c (prepend e b))
  have eq : spreadMap (prepend e b) univ ∘ pad ℝ p = spreadMap b univ := by
    funext x
    simpa using insert_probe e b x 0
  rwa [Function.comp_assoc,eq] at q

lemma pair_fewer (h : PairTest l τ (p+1)) : PairTest l τ p := by
  obtain ⟨ρ,δ,K,a,d,k,g⟩ := h
  exact ⟨_,_,_,a,d,k,fun s B ok => pair_shorten B (g s B ok)⟩

lemma from_pairs (hl : 2 ≤ l.val) (ht : 0 < τ) (h : PairTest l τ p) :
    Across l τ (p+2) := by
  obtain ⟨ρ,δ,K,hr,hd,hk,a⟩ := h
  obtain ⟨d,pd,f⟩ := per_depth hl ht
  obtain ⟨y,L,hy,hL,g⟩ := f 0
  let T := K * (2/(ρ/(p+1:ℝ)))^p
  let Z := L * (2 / ((y/(((p+2:ℕ):ℝ)+1))/(((p+2:ℕ):ℝ)+1)))^(p+2)
  have pos : 0 ≤ T := by unfold T; positivity
  refine ⟨min d δ,max Z T,lt_min pd hd,pos.trans (le_max_right _ _),?_⟩
  intro m M β C F s
  cases m with
  | zero =>
    have u := decay (by omega : 2 ≤ p+2) (Inputs.solved s) (by positivity) (g s (p+2))
    exact weaker (by unfold Z; positivity : 0 ≤ Z) (le_max_left _ _) (min_le_left _ _) u
  | succ m =>
    cases s with
    | step s B ok =>
      have hb := (Schur.history (tower_properties (data (Inputs.solved s)).2.1).1).1
      exact weaker pos (le_max_right _ _) (min_le_right _ _) (pair_decay B hb ok hr (a s B ok))

theorem pair_jets (hl : 2 ≤ l.val) (ht : 0 < τ) (h : PairTest l τ 2) :
    Uniform l τ 3 ∧ Uniform l τ 4 :=
  ⟨cubic (from_pairs hl ht (p := 1) (pair_fewer h)),quartic (from_pairs hl ht h)⟩

theorem finite_pair (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m p : ℕ, ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
      ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
      Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
      Solved τ M (β/l.val) (Schur.step l M τ C) B.output → PairResponse B p ρ δ K := by
  obtain ⟨δ,d,f⟩ := finite_force hl ht
  refine ⟨δ,d,?_⟩
  intro m p
  obtain ⟨ρ,K,hr,hk,g⟩ := f m (p+1)
  refine ⟨ρ/2,2*K/(ρ/2),half_pos hr,by positivity,?_⟩
  intro N β C F s B ok
  have hb := (Schur.history (tower_properties (data (Inputs.solved s)).2.1).1).1
  exact pair_of_force B hb ok hr (g s B ok)

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
