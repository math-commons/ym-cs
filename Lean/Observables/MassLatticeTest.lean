import MassRational

/-!
# A strict gap test on five signed readings with a shared mesh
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

open FiniteRead (placedPair validPair kernel_placed)

abbrev Cut := ℕ × Mesh 1

def refineBoxes : Filter Cut :=
  (atTop : Filter ℕ).bind fun n => Filter.map (Prod.mk n) BoxControl.fine

def sample (l : ℕ) (x : StateWord) (z : Cut) (j : ℕ) :=
  (InfiniteBox.sign x.data * observation l (placedPair (advance x j) x)
    z.1 z.1 z.1 {base} z.2).re

lemma refine_live : (refineBoxes).NeBot := by
  haveI := BoxControl.fine_live
  constructor
  intro h
  have q : ∀ᶠ _ in refineBoxes, False := by rw [h]; simp
  obtain ⟨n,b⟩ := (eventually_bind.mp q).exists
  exact (eventually_map.mp b).exists.choose_spec

theorem sample_limit (s : Scalar l r) (x : StateWord) (j : ℕ) :
    Tendsto (fun z => sample l x z j) refineBoxes (𝓝 (response l x j)) := by
  let P := placedPair (advance x j) x
  have a : Valid P := validPair _ _
  obtain ⟨_,_,b⟩ := infinite_words s
  rw [response,kernel_placed]
  refine Discrete.bind_limit
    (g:=fun n => (InfiniteBox.sign x.data * view l P n n n).re) ?_
      ((Complex.continuous_re.tendsto _).comp (((b _ a).1).const_mul _))
  filter_upwards [a.rooms] with n q
  rw [tendsto_map'_iff]
  exact (Complex.continuous_re.tendsto _).comp
    ((view_limit l (inside a q q q) q.1 q.1 q.1).const_mul (InfiniteBox.sign x.data))

def Violation (l : ℕ) (μ : ℝ) :=
  ∃ (q : Trial) (γ : ℝ), 0 < γ ∧ ∃ᶠ n in atTop, ∃ᶠ w in BoxControl.fine,
    γ < testValue μ (sample l (word q) (n,w))

theorem violation_iff (s : Scalar l r) (h : Survives l) :
    Violation l μ ↔ gap l < μ := by
  haveI := BoxControl.fine_live
  rw [rational_iff s h]
  have u (x : StateWord) :
      Tendsto (fun z => testValue μ (sample l x z)) refineBoxes (𝓝 (excess l μ x)) :=
    testValue_limit (b:=sample l x) μ (sample_limit s x)
  constructor
  · rintro ⟨q,γ,a,b⟩
    refine ⟨q,lt_of_lt_of_le a (ge_of_tendsto_of_frequently (u _) ?_)⟩
    intro v
    obtain ⟨n,y,z⟩ := (b.and_eventually (eventually_bind.mp v)).exists
    obtain ⟨w,i,j⟩ := (y.and_eventually (eventually_map.mp z)).exists
    exact j i.le
  rintro ⟨q,a⟩
  refine ⟨q,_,half_pos a,?_⟩
  have v := (u _).eventually (lt_mem_nhds (half_lt_self a))
  exact ((eventually_bind.mp v).mono fun _ z => (eventually_map.mp z).frequently).frequently

#print axioms refine_live
#print axioms sample_limit
#print axioms violation_iff

end YMCS.Marked.InfiniteBox.Mass
