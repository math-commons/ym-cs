import CrossFiniteSlab

/-!
# Testing only a dense set of shapes on the project's calibrated finite panels

We use the actual signed regulator profile and the existing ordered
approximation by positive finite matrices. For each tested shape a
subsequence suffices. Its choice can depend on the shape.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid Strip.Cutoff

variable {g R x y M : ℝ} {r : ℕ} {k : ℤ} {P : Period → ℝ} {F : Box}
variable {α w : ℕ → ℝ} {X : ℕ → ℝ} {U : Set (ℝ × ℝ)}

theorem two_blocks {H : Strip.Cutoff.Panel} {δ D f h : ℝ} {m : ℕ} (z : 0 < m)
    (u : V H) (l : ‖u‖ = 1) (p : 0 < D) (y : D ≤ Complex.re ⟪u,tick H m u⟫_ℂ)
    {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    {Q S : V H →L[ℂ] V H} {R : V H →ₗ[ℂ] B} (n : Module.finrank ℂ B ≤ r)
    (e : Cuts Q S R) (a : 0 ≤ f) (b : 0 ≤ h)
    (i : ‖Q.comp ((tick H m).comp Q)‖ ≤ D*f)
    (j : ‖S.comp ((tick H m).comp S)‖ ≤ D*h)
    (s : f+h ≤ exp (-M*(δ*m))) : BoundOnMatrix H δ r M := by
  have t := estimates_of_positive (tick_positive H m) (tick_sym H m) e.fine e.coarse p.le a b i j
  exact Or.inr ⟨m,u,D,f,h,√(f*h),B,inferInstance,inferInstance,inferInstance,Q,S,R,z,l,p,y,
    a,n,e,t,(sum_suffices a b (Real.sq_sqrt (mul_nonneg a b)).le).trans s⟩

theorem panel_above (a : Profile α w g k P) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (c : 0 < R) (u : 0 < x) (v : 0 < y)
    (T : Tower α w g k R x y) (j : ∃ᶠ i in atTop, BoundOnMatrix (T.panel i) (α i/R) r M)
    (h : HeatList (fun t => box P R t x y) X) : Above X r M := by
  have b := T.data a p e c u v
  have s := tendsto_pi_nhds.mp (b.ordered h)
  have l := le_of_tendsto_of_tendsto_of_frequently (s r) ((s 0).const_mul (exp (-M)))
    (j.mono fun i z => witness_bound (X:=T.list i)
      (matrix_witness (div_pos (p i) c) _ z) (b.nn i) (b.down i))
  apply transfer_test h one_pos
  rw [thermal,rpow_one,rpow_one,mul_one,div_le_iff₀ h.top]
  exact l

def shapeWindow (r : ℕ) :=
  Set.Icc (1:ℝ) (width r) ×ˢ Set.Icc (1:ℝ) (width r)

def denseShapes (U : Set (ℝ × ℝ)) (r : ℕ) :=
  U ⊆ shapeWindow r ∧ shapeWindow r ⊆ closure U

lemma positive_sides {s : ℝ × ℝ} (a : s ∈ shapeWindow r) : 0 < s.1 ∧ 0 < s.2 :=
  ⟨one_pos.trans_le a.1.1, one_pos.trans_le a.2.1⟩

lemma moving_shape (a : ContinuousOn P sizes) (c : 0 < R) {t : ℝ} (p : 0 < t)
    {s : ℕ → ℝ × ℝ} (h : ∀ i, s i ∈ shapeWindow r)
    (m : Tendsto s atTop (𝓝 (x,y))) (u : 0 < x) (v : 0 < y) :
    Tendsto (fun i => box P R t (s i).1 (s i).2) atTop (𝓝 (box P R t x y)) := by
  let L := fun j : ℝ × ℝ => ObservationGrid.cell (t*R) (j.1*R) (j.2*R)
  have q : Continuous L := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.mul continuous_const
    · exact continuous_snd.mul continuous_const
    exact continuous_const
  have b : Tendsto (L ∘ s) atTop (𝓝[sizes] (L (x,y))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨q.continuousAt.tendsto.comp m,Eventually.of_forall fun i => ?_⟩
    obtain ⟨d,f⟩ := positive_sides (h i)
    exact cell_live (mul_pos p c) (mul_pos d c) (mul_pos f c)
  exact (a (L (x,y)) (cell_live (mul_pos p c) (mul_pos u c) (mul_pos v c))).tendsto.comp b

theorem dense_window (a : ContinuousOn P sizes) (c : 0 < R) (z : Trace (box P R))
    (d : denseShapes U r)
    (b : ∀ j ∈ U, ∀ Y, HeatList (fun t => box P R t j.1 j.2) Y → Above Y r M) :
    Window (box P R) r M := by
  intro x hx y hy X h
  obtain ⟨s,m,l⟩ := mem_closure_iff_seq_limit.mp (d.2 (show (x,y) ∈ shapeWindow r from ⟨hx,hy⟩))
  have q := fun i => d.1 (m i)
  choose Y e using fun i => z.lists (positive_sides (q i)).1 (positive_sides (q i)).2
  have v : Approx (fun t => box P R t x y) Y atTop := by
    refine ⟨Eventually.of_forall (fun i => ⟨(e i).1,(e i).2.1⟩),?_,?_⟩
    · intro n p
      exact Eventually.of_forall fun i => ((e i).2.2 n (by positivity)).summable
    intro n p
    have f := (moving_shape a c (t:=n) (by positivity) q l
      (one_pos.trans_le hx.1) (one_pos.trans_le hy.1)).rexp
    exact f.congr fun i => ((e i).2.2 n (by positivity)).tsum_eq.symm
  apply v.above h
  refine Eventually.of_forall fun i => ?_
  have f := (b _ (m i) _ (e i)).term (e i) one_pos (le_refl _)
  rwa [thermal,rpow_one,rpow_one,mul_one,div_le_iff₀ (e i).top] at f

def PanelTests (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) (r : ℕ) (M : ℝ) (U : Set (ℝ × ℝ)) :=
  ∀ j ∈ U, ∃ T : Tower α w g k R j.1 j.2, ∃ᶠ i in atTop, BoundOnMatrix (T.panel i) (α i/R) r M

theorem panel_route (a : Profile α w g k P) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (c : 0 < R) (o : 0 < g) (j : 0 < r)
    (kP : Candidate g k P) (d : denseShapes U r) (b : PanelTests α w g k R r M U)
    (f : cubeDrop (box P R) r + overhead r < M) (z : ℝ) :
    Result (box (slide P z) R) r ∧ ∃ μ, 0 < μ ∧ Strip.Reconstructs (box (slide P z) R) μ := by
  have t := actual_trace o kP c 0
  rw [show slide P 0 = P by funext L; simp [slide]] at t
  apply transfer_route o kP c j _ f
  apply dense_window a.1 c t d
  intro s hs Y h
  obtain ⟨u,v⟩ := positive_sides (d.1 hs)
  obtain ⟨T,wT⟩ := b _ hs
  exact panel_above a p e c u v T wT h

/-- The profile and a sequence of physical cutoffs exist before the slab tests.
The panel calibration and convergence require no additional hypotheses. -/
theorem calibrated_gap (k : ℤ) (o : 0 < g) :
    ∃ (P : Period → ℝ) (α : ℕ → ℝ), Candidate g k P ∧ TrueLimit g k P ∧
      (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧ Profile α (truePrice α g k) g k P ∧
      (∀ R x y : ℝ, Nonempty (Tower α (truePrice α g k) g k R x y)) ∧
      ∀ {R : ℝ} {r : ℕ} {M : ℝ} {U : Set (ℝ × ℝ)}, 0 < R → 0 < r → denseShapes U r →
      PanelTests α (truePrice α g k) g k R r M U → cubeDrop (box P R) r + overhead r < M →
      ∀ z : ℝ, Result (box (slide P z) R) r ∧
        ∃ μ, 0 < μ ∧ Strip.Reconstructs (box (slide P z) R) μ := by
  obtain ⟨P,kP,l,_⟩ := Descent.common_profile k o
  obtain ⟨α,p,e,v⟩ := kP.2
  exact ⟨P,α,kP,l,p,e,v,towers p o _ k,fun c j d b f => panel_route v p e c o j kP d b f⟩

end YMCS.Five.Exterior.Slab
