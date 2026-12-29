import ClusterProduct

/-!
# Rational centered trials and persistence of a strict violation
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

open Mass

def Ratio (l : ℕ) (μ : ℝ) :=
  ∀ w : Trial, centered l (word w) 1 ≤ exp (-μ)^2 * centered l (word w) 0

def checkValue (μ : ℝ) (a : ℕ → ℝ) (z : ℂ) :=
  (a 2 - ‖z‖^2) - exp (-μ)^2 * (a 0 - ‖z‖^2)

lemma check_limit {ι : Type*} {J : Filter ι} {b : ι → ℕ → ℝ} {Z : ι → ℂ} {y : ℂ}
    (μ : ℝ) (h : ∀ j, Tendsto (fun i => b i j) J (𝓝 (f j))) (p : Tendsto Z J (𝓝 y)) :
    Tendsto (fun i => checkValue μ (b i) (Z i)) J (𝓝 (checkValue μ f y)) :=
  ((h 2).sub (p.norm.pow 2)).sub (((h 0).sub (p.norm.pow 2)).const_mul _)

lemma nearby_center (s : Scalar l r) (x : StateWord)
    (e : exp (-μ)^2 * centered l x 0 < centered l x 1) :
    ∀ᶠ v in 𝓝 x.data.pos, Upper ⟨x.data.labels,v⟩ ∧
      0 < checkValue μ (dataAt l ⟨x.data.labels,v⟩) (plane l ⟨x.data.labels,v⟩) := by
  have h := check_limit (b:=fun v => dataAt l ⟨x.data.labels,v⟩) μ
    (data_continuous s x.upper) (plane_continuous s x.data.labels x.upper.1).tendsto
  have p : ∀ᶠ v in 𝓝 x.data.pos, ∀ j, 0 < v j 2 := by
    refine eventually_all.mpr fun j => ?_
    have y : Tendsto (fun v : Locations x.count => v j 2) (𝓝 x.data.pos) (𝓝 (x.data.pos j 2)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tendsto_id j) 2
    exact y.eventually (lt_mem_nhds (x.upper.2 j))
  have u : 0 < checkValue μ (dataAt l x.data) (plane l x.data) := sub_pos.mpr e
  exact ((nearby_injective x.upper.1).and p).and (h.eventually (lt_mem_nhds u))

theorem Ratio.real (s : Scalar l r) (a : Ratio l μ) (x : StateWord) :
    centered l x 1 ≤ exp (-μ)^2 * centered l x 0 := by
  by_contra! b
  obtain ⟨z,t⟩ := rational_tendsto x.data.pos
  obtain ⟨n,c,y⟩ := (t.eventually (nearby_center s x b)).exists
  exact (a ⟨⟨x.count,x.data.labels,z n⟩,c⟩).not_gt (sub_pos.mp y)

theorem Ratio.iterate (s : Scalar l r) (a : Ratio l μ) (x : StateWord) (n : ℕ) :
    centered l x n ≤ exp (-(n:ℝ)*μ)^2 * centered l x 0 := by
  obtain ⟨_,_,B,i,m,c,G,ψ,g⟩ := construct s
  induction n with
  | zero => simp
  | succ n ih =>
    have p := a.real s (advance x n)
    rw [center_shift g,center_shift g,add_zero] at p
    refine p.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc,← mul_pow,← exp_add,Nat.cast_succ]
    ring_nf

#print axioms check_limit
#print axioms nearby_center
#print axioms Ratio.real
#print axioms Ratio.iterate

end YMCS.Marked.InfiniteBox.Space
