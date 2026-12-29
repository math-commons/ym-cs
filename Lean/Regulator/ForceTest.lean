import LinkEnvelope
/-!
Reduction to one observed prediction at a time. Only p = 2 and 3 are
needed. No spatial derivative of a full sum has to be estimated.
-/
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
open Germ
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)

variable {p : ℕ} {ρ δ K : ℝ}

def localized (e : AngleSlot M) (b : ListOf M p) (i : Fin p) :=
  (force B e ∘ spreadMap b univ) - (force B e ∘ spreadMap b (univ.erase i))

def span (a c : AngleSlot N) :=
  univ.sup fun i => (Ward.Path.offset a.1.1 c.1.1 i).natAbs

def Response (p : ℕ) (ρ δ K : ℝ) : Prop :=
  ∀ (e : AngleSlot M) (b : ListOf M p) (i : Fin p),
    Extension ρ (K * Real.exp (-δ * span (b i) e)) (localized B e b i)

lemma exact_force (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (b : ListOf M (p+1)) :
    derivative (β/l.val) B.output b =
      iteratedFDeriv ℝ p (force B (b (Fin.last p))) 0 (fun i => unit (b i.castSucc)) := by
  let v := fun j => unit (b j)
  let e := b (Fin.last p)
  let L := ContinuousLinearMap.apply ℝ ℝ (unit e)
  let f := value (β/l.val) B.output
  have a : ContDiffAt ℝ p (fderiv ℝ f) 0 :=
    (analytic ok).analyticAt.fderiv.contDiffAt
  have z : L ∘ fderiv ℝ f =ᶠ[𝓝 0] force B e := envelope B hb ok e
  have g := (z.iteratedFDeriv ℝ p).self_of_nhds
  rw [L.iteratedFDeriv_comp_left a le_rfl] at g
  rw [derivative,iteratedFDeriv_succ_apply_right,← g]
  rfl

lemma smooth_force (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output) (e : AngleSlot M) :
    ContDiffAt ℝ ω (force B e) 0 := by
  let L := ContinuousLinearMap.apply ℝ ℝ (unit e)
  have a : ContDiffAt ℝ ω (L ∘ fderiv ℝ (value (β/l.val) B.output)) 0 :=
    L.contDiff.contDiffAt.comp _ (analytic ok).analyticAt.fderiv.contDiffAt
  exact a.congr_of_eventuallyEq (envelope B hb ok e).symm

lemma remove_one {f : Vars N → ℝ} (a : ContDiffAt ℝ ω f 0)
    (b : ListOf N p) (i : Fin p) :
    let d := f ∘ spreadMap b univ - f ∘ spreadMap b (univ.erase i)
    ContDiffAt ℝ p d 0 ∧ iteratedFDeriv ℝ p d 0 pulse =
      iteratedFDeriv ℝ p f 0 (fun j => unit (b j)) := by
  have h : ContDiffAt ℝ p f 0 := a.of_le (by simp)
  have c (s : Finset (Fin p)) : ContDiffAt ℝ p (f ∘ spreadMap b s) 0 := by
    apply ContDiffAt.comp _ _ (spreadMap b s).contDiff.contDiffAt
    rw [map_zero]; exact h
  refine ⟨(c _).sub (c _),?_⟩
  rw [iteratedFDeriv_sub_apply (c _) (c _),_root_.sub_apply,right h,right h]
  simp only [spread_single,mem_univ,ite_true]
  apply sub_eq_self.mpr
  exact ContinuousMultilinearMap.map_coord_zero _ i (by simp)

lemma force_bound (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (hr : 0 < ρ) (h : Response B p ρ δ K) (b : ListOf M (p+1)) (i : Fin p) :
    |derivative (β/l.val) B.output b| ≤ (K * (2/(ρ/(p+1:ℝ)))^p) *
      Real.exp (-δ * span (b i.castSucc) (b (Fin.last p))) := by
  let e := b (Fin.last p)
  let c := fun j : Fin p => b j.castSucc
  obtain ⟨a,u⟩ := remove_one (smooth_force B hb ok e) c i
  have z := h e c i
  have d : (p+1:ℝ)*(ρ/(p+1:ℝ)) = ρ := mul_div_cancel₀ _ (by positivity)
  rw [← d] at z
  rw [exact_force B hb ok b,← u]
  exact (extract a (by positivity) z).trans_eq (by unfold c e; ring)

theorem from_response (hp : 0 < p) (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (hr : 0 < ρ) (h : Response B p ρ δ K) :
    Decay (p+1) δ (K * (2/(ρ/(p+1:ℝ)))^p) (β/l.val) B.output := by
  intro b
  obtain ⟨i,j,ne,dist⟩ := farthest (by omega) b
  let σ := Equiv.swap j (Fin.last p)
  have endeq : σ (Fin.last p) = j := Equiv.swap_apply_right _ _
  have pre : σ.symm i ≠ Fin.last p := by
    intro q
    apply ne
    rw [← endeq,← q,Equiv.apply_symm_apply]
  let u : Fin p := (σ.symm i).castPred pre
  have eq : σ u.castSucc = i := by
    rw [show u.castSucc = σ.symm i from Fin.castSucc_castPred _ _,Equiv.apply_symm_apply]
  have x := force_bound B hb ok hr h (b ∘ σ) u
  have perm : derivative (β/l.val) B.output (b ∘ σ) = derivative (β/l.val) B.output b :=
    (analytic ok).iteratedFDeriv_comp_perm (fun i => unit (b i)) σ
  rw [perm,Function.comp_apply,Function.comp_apply,eq,endeq] at x
  rw [← dist]
  exact x

def ForceTest (l : ℕ+) (τ : ℝ) (p : ℕ) : Prop :=
  ∃ ρ δ K : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 ≤ K ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
    Solved τ M (β/l.val) (Schur.step l M τ C) B.output → Response B p ρ δ K

lemma weaker {K' δ' : ℝ} (hp : 0 ≤ K) (k : K ≤ K') (d : δ' ≤ δ)
    (h : Decay p δ K β F) : Decay p δ' K' β F := by
  intro b
  exact (h b).trans (mul_le_mul k (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg d) (Nat.cast_nonneg _))) (Real.exp_pos _).le (hp.trans k))

theorem from_force_test (hl : 2 ≤ l.val) (ht : 0 < τ) (hp : 0 < p) (h : ForceTest l τ p) :
    Across l τ (p+1) := by
  obtain ⟨ρ,δ,K,hr,hd,hk,a⟩ := h
  obtain ⟨d,pd,f⟩ := per_depth hl ht
  obtain ⟨y,L,hy,hL,g⟩ := f 0
  let T := K * (2/(ρ/(p+1:ℝ)))^p
  let Z := L * (2 / ((y/(((p+1:ℕ):ℝ)+1))/(((p+1:ℕ):ℝ)+1)))^(p+1)
  have pos : 0 ≤ T := by unfold T; positivity
  refine ⟨min d δ,max Z T,lt_min pd hd,pos.trans (le_max_right _ _),?_⟩
  intro m M β C F s
  cases m with
  | zero =>
    have u := decay (by omega : 2 ≤ p+1) (Inputs.solved s) (by positivity) (g s (p+1))
    exact weaker (by unfold Z; positivity : 0 ≤ Z) (le_max_left _ _) (min_le_left _ _) u
  | succ m =>
    cases s with
    | step s B ok =>
      have hb := (Schur.history (tower_properties (data (Inputs.solved s)).2.1).1).1
      exact weaker pos (le_max_right _ _) (min_le_right _ _) (from_response B hp hb ok hr (a s B ok))

theorem via_observable (hl : 2 ≤ l.val) (ht : 0 < τ) (hp : 0 < p) (h : ForceTest l τ p) :
    Uniform l τ (p+1) := convert_price hp (from_force_test hl ht hp h)

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
