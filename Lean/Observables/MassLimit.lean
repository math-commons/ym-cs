import MassRecovery

/-!
# The exact clover gap as an ordered limit of finite signed readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Mass
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

def trials : Filter (ℕ × Cut) :=
  (atTop : Filter ℕ).bind fun n => Filter.map (Prod.mk n) refineBoxes

lemma trials_live : trials.NeBot := by
  haveI := refine_live
  constructor
  intro h
  have q : ∀ᶠ _ in trials, False := by rw [h]; simp
  obtain ⟨n,b⟩ := (eventually_bind.mp q).exists
  exact (eventually_map.mp b).exists.choose_spec

def estimate (l : ℕ) (u : ℕ → Trial) (z : ℕ × Cut) := regulator l u z.1 z.2

theorem recovery (s : Scalar l r) {u : ℕ → Trial} (h : Function.Surjective u) :
    Tendsto (estimate l u) trials (𝓝 (factor l)) := by
  refine Discrete.bind_limit ?_ (model_limit s h)
  refine Eventually.of_forall fun n => ?_
  rw [tendsto_map'_iff]
  exact regulator_limit s u n

lemma factor_log (a : Survives l) : -log (factor l)/2 = gap l := by
  rw [factor,if_pos a,log_pow,log_exp]
  push_cast;ring

theorem exact_recovery (s : Scalar l r) (a : Survives l)
    {u : ℕ → Trial} (h : Function.Surjective u) :
    (∀ᶠ z in trials, 0 < estimate l u z) ∧
    Tendsto (fun z => -log (estimate l u z)/2) trials (𝓝 (gap l)) := by
  have p := (factor_pos l).mpr a
  refine ⟨(recovery s h).eventually (lt_mem_nhds p),?_⟩
  have q := ((recovery s h).log p.ne').neg.div_const 2
  rwa [factor_log a] at q

theorem iterated (s : Scalar l r) (a : Survives l) {u : ℕ → Trial}
    (h : Function.Surjective u) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ᶠ w in BoxControl.fine,
      0 < regulator l u n (j,w) ∧ |-log (regulator l u n (j,w))/2 - gap l| < ε := by
  obtain ⟨p,v⟩ := exact_recovery s a h
  have b := p.and (Metric.tendsto_nhds.mp v ε e)
  apply (eventually_bind.mp b).mono
  intro n z
  apply (eventually_bind.mp (eventually_map.mp z)).mono
  intro j y
  exact (eventually_map.mp y).mono fun w q => ⟨q.1,by simpa only [Real.dist_eq,estimate] using q.2⟩

#print axioms trials_live
#print axioms recovery
#print axioms factor_log
#print axioms exact_recovery
#print axioms iterated

end YMCS.Marked.InfiniteBox.Mass
