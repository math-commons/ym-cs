import MassSamples

/-!
# A fixed countable family of rational trial words suffices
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

abbrev Positions (m : ℕ) := Fin m → Axis → ℚ

def realSites (q : Positions m) : Locations m := fun i k => (q i k:ℝ)

lemma rational_tendsto (v : Locations m) :
    ∃ z : ℕ → Positions m, Tendsto (fun n => realSites (z n)) atTop (𝓝 v) := by
  have a (x : ℝ) : ∃ u : ℕ → ℚ, Tendsto (fun n => (u n:ℝ)) atTop (𝓝 x) := by
    obtain ⟨w,h,y⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
    choose u e using h
    exact ⟨u,y.congr fun n => (e n).symm⟩
  choose q d using a
  exact ⟨fun n i k => q (v i k) n,tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr
    fun k => d (v i k)⟩

abbrev Data := Σ m : ℕ, (Fin m → Label) × Positions m

def datum (z : Data) : Plan z.1 := ⟨z.2.1,realSites z.2.2⟩

abbrev Trial := {z : Data // Upper (datum z)}

def word (q : Trial) : StateWord := ⟨q.val.1,datum q.val,q.property⟩

lemma rational_witness (s : Scalar l r) (e : 0 < excess l μ w₀) :
    ∃ q : Trial, 0 < excess l μ (word q) := by
  obtain ⟨z,b⟩ := rational_tendsto w₀.data.pos
  obtain ⟨n,a,y⟩ := (b.eventually (nearby_failure s e)).exists
  exact ⟨⟨⟨w₀.count,w₀.data.labels,z n⟩,a⟩,y⟩

theorem rational_iff (s : Scalar l r) (h : Survives l) :
    gap l < μ ↔ ∃ q : Trial, 0 < excess l μ (word q) := by
  rw [failure_iff s h]
  exact ⟨fun ⟨_,a⟩ => rational_witness s a,fun ⟨q,a⟩ => ⟨word q,a⟩⟩

theorem listable : ∃ u : ℕ → Trial, Function.Surjective u := by
  haveI : Nonempty Trial :=
    ⟨⟨⟨0,Fin.elim0,Fin.elim0⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  exact exists_surjective_nat Trial

#print axioms rational_tendsto
#print axioms rational_witness
#print axioms rational_iff
#print axioms listable

end YMCS.Marked.InfiniteBox.Mass
