import ThreeMassThree

/-!
# The sharp temporal rate is the common clustering threshold in all directions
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

open Space

def AllPairs (l : ℕ) (μ : ℝ) :=
  ∀ {m n : ℕ} (P : Plan m) (D : Plan n), Function.Injective P.pos → Function.Injective D.pos →
    UniformTail μ (Space.corr l P D) (plateau l P D)

theorem pairs_of_decay (s : Scalar l r) (v : 0 < μ) (d : Decay l μ) : AllPairs l μ := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  obtain ⟨U,h⟩ := action g.products
  intro m n P D a e
  obtain ⟨z,b⟩ := uniform s h g v ((g.gap _ v).mpr d) a e
  rwa [plateau_eq v b]

lemma AllPairs.responses (a : AllPairs l μ) (x : StateWord) :
    ∃ z B C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, B ≤ j → |response l x j-z| ≤ C*exp (-μ*j) := by
  let Z := plateau l x.data (reflect x.data)
  obtain ⟨B,C,_,p,t⟩ := a x.data (reflect x.data) x.upper.1 (reflect_inj x.upper.1)
  refine ⟨(InfiniteBox.sign x.data * Z).re,B,C,p,fun j k => ?_⟩
  have m := clock_norm j (by positivity)
  have e := t (clock j) (by rwa [m])
  rw [m] at e
  unfold response kernel gram
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← mul_sub,norm_mul,FiniteRead.parity_unit,one_mul]
  simp only [advance,NNReal.coe_natCast]
  exact e

lemma AllPairs.sparse (v : 0 < μ) (a : AllPairs l μ) : Sparse l μ := by
  intro w
  obtain ⟨z,B,C,p,t⟩ := a.responses (word w)
  refine ⟨2*C+1,by positivity,Eventually.frequently ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with j e
  change B ≤ (j:ℝ) at e
  have a₀ := (abs_le.mp (t (j+j) (by push_cast;linarith))).2
  have a₂ := (abs_le.mp (t (j+j+2) (by push_cast;linarith))).1
  push_cast at a₀ a₂
  have b : exp (-μ*((j:ℝ)+j)) = exp (-(j:ℝ)*μ)^2 := by
    rw [sq,← exp_add];ring_nf
  have f := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -μ*((j:ℝ)+j+2) ≤ -μ*(j+j) by linarith)) p
  rw [b] at f a₀
  unfold slope
  linarith only [f,a₀,a₂,sq_nonneg (exp (-(j:ℝ)*μ))]

theorem pairs_iff (s : Scalar l r) (v : 0 < μ) : AllPairs l μ ↔ Decay l μ :=
  ⟨fun b => Sparse.decay s (b.sparse v),pairs_of_decay s v⟩

theorem sharp_pairs (s : Scalar l r) (h : Survives l) (v : 0 < μ) :
    AllPairs l μ ↔ μ ≤ gap l := (pairs_iff s v).trans (threshold s h)

#print axioms pairs_of_decay
#print axioms AllPairs.responses
#print axioms AllPairs.sparse
#print axioms pairs_iff
#print axioms sharp_pairs

end YMCS.Marked.InfiniteBox.Mass
