import StripCutWordOSInvariant
import StripCutWordOSSlots
/-! Compatibility with any relabeling and any family of allowed independent delays on common mesh and volume selectors. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}
variable {B : Law} {τ₀ : ℕ → ℝ≥0}

def Selected (g : ℝ) (k : ℤ) (U : Families α R L d) (h μ : ℝ)
    (t φ : ℕ → ℕ) (A : Law) : Prop :=
  ∃ Z, (∀ i, Local g k U h i t (Z i)) ∧ Iter g k U h μ (fun _ => t) φ Z A.data ∧
    (∀ i, ‖origin A i‖ ≤ 1) ∧ Gap A (μ/2)

def delayed (U : Families α R L d) (ι : ℕ → ℕ) (x : ℝ) (τ : ℕ → ℝ≥0) :=
  positioned (fun j => U (ι j)) (slots α R x) (fun j => slots α R (τ j))

def restriction (ι : ℕ → ℕ) (E : ℝ → Mixed.Table) (b : ℝ) : Mixed.Table :=
  fun i j => E b (ι i) (ι j)

lemma restrict_local {i : ℕ} (u : Local g k U h i ψ E) (ι : ℕ → ℕ) :
    Local g k (fun j => U (ι j)) h i ψ (restriction ι E) :=
  ⟨fun b p r m n a c j l => u.read b p r m n a c (ι j) (ι l)⟩

theorem selected_link (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (l : Tendsto L atTop atTop)
    (w : Width α R d h) (c : ∀ i, (τ₀ i : ℝ) ≤ x)
    (a : Selected g k U h μ ψ φ A)
    (b : Selected g k (delayed U ι x τ₀) (h+x) μ ψ φ B) :
    ∃ u : Link B A, u.index = ι ∧ u.lag = τ₀ := by
  obtain ⟨Z,s,e,_⟩ := a
  obtain ⟨W,t,f,_⟩ := b
  have v : Outer (fun i => restriction ι (Z i)) φ (restriction ι A.data) :=
    fun b y i j => e.outer b y (ι i) (ι j)
  refine ⟨⟨ι,τ₀,fun b y i j => ?_⟩,rfl,rfl⟩
  have m := slots_offsets (τ := fun i => (τ₀ i : ℝ)) p z r (fun i => (τ₀ i).property) c
  have d₁ := slots_width p z r w ((τ₀ 0).property.trans (c 0))
  have v₁ := plane_translate (fun i => restrict_local (s i) ι) t p z q r w d₁ m l
    f.volume v f.outer y
  exact congrFun (congrFun v₁.symm i) j

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
