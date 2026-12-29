import MassWitness

/-!
# Five nearby readings and the open strict-violation condition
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

def testValue (μ : ℝ) (a : ℕ → ℝ) :=
  (a 2 - 2*a 3 + a 4) - exp (-μ)^2 * (a 0 - 2*a 1 + a 2)

lemma testValue_limit {ι : Type*} {J : Filter ι} {b : ι → ℕ → ℝ}
    (μ : ℝ) (h : ∀ j, Tendsto (fun i => b i j) J (𝓝 (f j))) :
    Tendsto (fun i => testValue μ (b i)) J (𝓝 (testValue μ f)) :=
  (((h 2).sub ((h 3).const_mul 2)).add (h 4)).sub
    ((((h 0).sub ((h 1).const_mul 2)).add (h 2)).const_mul _)

lemma testValue_eq (l : ℕ) (μ : ℝ) (x : StateWord) :
    testValue μ (response l x) = excess l μ x := rfl

def dataAt (l : ℕ) (P : Plan m) (j : ℕ) :=
  (gram l (move P (j:ℝ≥0)) P).re

lemma sample_positions (p : Fin m → Label) (j : ℕ) :
    Continuous (fun v : Locations m => (pair (move ⟨p,v⟩ (j:ℝ≥0)) ⟨p,v⟩).pos) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  induction i using Fin.addCases
  · simp only [pair,move,shift,Fin.append_left]
    fun_prop
  simp only [pair,Fin.append_right,Function.comp_apply,negateTime]
  split <;> fun_prop

lemma data_continuous (s : Scalar l r) (a : Upper P) (j : ℕ) :
    Tendsto (fun v => dataAt l ⟨P.labels,v⟩ j) (𝓝 P.pos) (𝓝 (dataAt l P j)) := by
  have y := pair_inj (a.move_upper _ (j:ℝ≥0).2) a
  have b := (plane_continuous s (Fin.append P.labels P.labels) y).tendsto.comp ((sample_positions P.labels j).tendsto P.pos)
  exact (Complex.continuous_re.tendsto _).comp (b.const_mul (InfiniteBox.sign P))

theorem nearby_failure (s : Scalar l r) (e : 0 < excess l μ w₀) :
    ∀ᶠ v in 𝓝 w₀.data.pos, Upper ⟨w₀.data.labels,v⟩ ∧
      0 < testValue μ (dataAt l ⟨w₀.data.labels,v⟩) := by
  have h := testValue_limit (b:=fun v => dataAt l ⟨w₀.data.labels,v⟩) μ
    (data_continuous s w₀.upper)
  have p : ∀ᶠ v in 𝓝 w₀.data.pos, ∀ j, 0 < v j 2 := by
    refine eventually_all.mpr fun j => ?_
    have y : Tendsto (fun v : Locations w₀.count => v j 2) (𝓝 w₀.data.pos) (𝓝 (w₀.data.pos j 2)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tendsto_id j) 2
    exact y.eventually (lt_mem_nhds (w₀.upper.2 j))
  have u : 0 < testValue μ (dataAt l w₀.data) := e
  exact ((nearby_injective w₀.upper.1).and p).and (h.eventually (lt_mem_nhds u))

#print axioms testValue_limit
#print axioms testValue_eq
#print axioms sample_positions
#print axioms data_continuous
#print axioms nearby_failure

end YMCS.Marked.InfiniteBox.Mass
