import ClusterVariance

/-!
# Unique stationary state exactly characterizes ordinary exponential clustering
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

def ProductLaw (l : ℕ) (μ : ℝ) :=
  ∀ {m n : ℕ} (P : Plan m) (D : Plan n), Function.Injective P.pos → Function.Injective D.pos →
    UniformTail μ (corr l P D) (plane l P * plane l D)

theorem ProductLaw.factors (p : ProductLaw l μ) (v : 0 < μ) : Factors l :=
  fun _ _ i j => plateau_eq v (p _ _ i j)

theorem product_iff (v : 0 < μ) :
    ProductLaw l μ ↔ Factors l ∧ Mass.AllPairs l μ := by
  refine ⟨fun p => ⟨p.factors v,?_⟩,fun ⟨a,b⟩ => ?_⟩
  · intro m n P D i j
    rw [p.factors v P D i j]
    exact p _ _ i j
  intro P D i j
  rw [← a P D i j]
  exact b _ _ i j

theorem ProductLaw.fades (g : Theory l A φ) (p : ProductLaw l μ) (v : 0 < μ) :
    Cylinder.Fades l := by
  intro x
  have t := (p x.data (reflect x.data) x.upper.1 (reflect_inj x.upper.1)).vertical v
  have e : Tendsto (fun n : ℕ => (n:ℝ)+n) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add_atTop tendsto_natCast_atTop_atTop
  have b := (t.comp e).sub_const (plane l x.data * plane l (reflect x.data))
  rw [sub_self] at b
  have a := Complex.continuous_re.continuousAt.tendsto.comp (b.const_mul (InfiniteBox.sign x.data))
  rw [mul_zero,Complex.zero_re] at a
  refine a.congr fun n => ?_
  rw [Cylinder.fluctuation_eq,← center_eq g,central_entry g]
  rfl

variable [CompleteSpace E]

theorem factors_iff (s : Scalar l r) (g : Theory l A φ) : Factors l ↔ UniqueVacuum A φ := by
  obtain ⟨_,μ,v,t⟩ := scalar_gap s
  refine ⟨fun a => ?_,factors s g⟩
  have w : Mass.AllPairs l μ := Mass.pairs_of_decay s v ((g.gap μ v).mp (t g))
  exact (ProductLaw.fades g ((product_iff v).mpr ⟨a,w⟩) v).unique g

theorem connected_iff (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) :
    ProductLaw l μ ↔ UniqueVacuum A φ ∧ Gap A μ := by
  rw [product_iff v,factors_iff s g,Mass.pairs_iff s v,g.gap μ v]

theorem connected_sharp (s : Scalar l 1) (h : Survives l) (v : 0 < μ) :
    ProductLaw l μ ↔ μ ≤ Mass.gap l := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  rw [connected_iff s g v,and_iff_right (g.unique s),g.gap μ v,Mass.threshold s h]

#print axioms ProductLaw.factors
#print axioms product_iff
#print axioms ProductLaw.fades
#print axioms factors_iff
#print axioms connected_iff
#print axioms connected_sharp

end YMCS.Marked.InfiniteBox.Space
