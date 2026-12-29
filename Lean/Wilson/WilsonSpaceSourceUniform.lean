import WilsonSpaceSourceLimit
/-!
# Uniform convergence of the mixed point-window probe over its spatial translates
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


lemma uniform_by_cost {A B : Type} [TopologicalSpace A] [CompactSpace A] [PseudoMetricSpace B]
    {f : ℕ → B → ℂ} {g : B → ℂ} {M : ℝ} (u : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (s : Continuous g) (e : ∀ᶠ i in atTop, ∀ x y, dist (f i x) (f i y) ≤ dist x y * M)
    {a : A → B} (v : Continuous a) :
    TendstoUniformly (fun i y => f i (a y)) (g ∘ a) atTop := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro y
  have d : Tendsto Prod.fst (atTop ×ˢ 𝓝 y) (atTop:Filter ℕ) := tendsto_fst
  have j : Tendsto (fun z : ℕ × A => a z.2) (atTop ×ˢ 𝓝 y) (𝓝 (a y)) :=
    v.continuousAt.tendsto.comp tendsto_snd
  have r : Tendsto (fun z : ℕ × A => f z.1 (a z.2)) (atTop ×ˢ 𝓝 y) (𝓝 (g (a y))) := by
    refine ((u _).comp d).congr_dist ?_
    have c := ((tendsto_const_nhds (x:=a y)).dist j).mul_const M
    rw [dist_self,zero_mul] at c
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ((d.eventually e).mono fun _ h => h _ _) c
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  simpa only [Function.comp_def,dist_self] using
    (s.continuousAt.tendsto.comp j).dist r

include r w z

theorem anchor_uniform (p q : ℕ) (s t : Date) (f : Window)
    (j : Near (span N) atTop x ((s.val+t.val)/2)) :
    TendstoUniformly (fun i v => halfTest N b k L p q (shifted v f) i (x i) 0)
      (fun v => ⟪probes u r (q,shifted v f,s),retained u r w z p t⟫_ℂ) atTop := by
  refine uniform_by_cost
    (f:=fun i g => halfTest N b k L p q g i (x i) 0)
    (g:=fun g => ⟪probes u r (q,g,s),retained u r w z p t⟫_ℂ)
    (a:=fun v => shifted v f) (M:=modulus θ (pad ((s.val+t.val)/2))+1)
    (fun _ => anchor_limit u r w z p q s t tendsto_const_nhds j)
    ((probe_cont u r q s).inner continuous_const) ?_
    (shifted_continuous.comp (continuous_id.prodMk (continuous_const (y:=f))))
  filter_upwards [u.tests.amount p q j (mean_date s t)] with i h
  exact fun _ _ => perturb_half _ _ _ _ _ _ h

#print axioms uniform_by_cost
#print axioms anchor_uniform
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
