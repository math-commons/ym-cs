import MassLatticeTest

/-!
# A stable transform of five readings including the case of zero norm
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

def cushion (n : ℕ) := 1 / ((n:ℝ)+1)

def fraction (n : ℕ) (a b : ℝ) := max b 0 / (max a 0 + cushion n)

def measured (n : ℕ) (a : ℕ → ℝ) :=
  fraction n (a 0 - 2*a 1 + a 2) (a 2 - 2*a 3 + a 4)

lemma cushion_pos (n : ℕ) : 0 < cushion n := by unfold cushion;positivity

lemma cushion_zero : Tendsto cushion atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ =>
    (show (n:ℝ) ≤ n+1 by simp)) tendsto_natCast_atTop_atTop)

lemma denominator (a : ℝ) (n : ℕ) : 0 < max a 0 + cushion n :=
  add_pos_of_nonneg_of_pos (le_max_right _ _) (cushion_pos _)

lemma fraction_nn (n : ℕ) (a b : ℝ) : 0 ≤ fraction n a b :=
  div_nonneg (le_max_right _ _) (denominator _ _).le

lemma fraction_le (n : ℕ) {a b c : ℝ} (u : 0 ≤ c) (h : b ≤ c*a) :
    fraction n a b ≤ c := by
  rw [fraction,div_le_iff₀ (denominator _ _)]
  exact max_le (h.trans (mul_le_mul_of_nonneg_left
    ((le_max_left _ _).trans (le_add_of_nonneg_right (cushion_pos n).le)) u))
      (mul_nonneg u (denominator _ _).le)

lemma measured_limit {ι : Type*} {J : Filter ι} {b : ι → ℕ → ℝ}
    (n : ℕ) (h : ∀ j, Tendsto (fun i => b i j) J (𝓝 (f j))) :
    Tendsto (fun i => measured n (b i)) J (𝓝 (measured n f)) := by
  have a := (((h 0).sub ((h 1).const_mul 2)).add (h 2)).max (tendsto_const_nhds (x:=(0:ℝ)))
  have d := (((h 2).sub ((h 3).const_mul 2)).add (h 4)).max (tendsto_const_nhds (x:=(0:ℝ)))
  exact d.div (a.add_const (cushion n)) (denominator _ _).ne'

lemma measured_eq (l n : ℕ) (x : StateWord) :
    measured n (response l x) = fraction n (curvature l x 0) (curvature l x 1) := rfl

lemma fraction_limit {a : ℝ} (p : 0 < a) (b : ℝ) :
    Tendsto (fun n => fraction n a b) atTop (𝓝 (max b 0 / a)) := by
  have u := cushion_zero.const_add (max a 0)
  rw [add_zero,max_eq_left p.le] at u
  simp only [fraction,max_eq_left p.le]
  exact tendsto_const_nhds.div u p.ne'

#print axioms cushion_pos
#print axioms cushion_zero
#print axioms denominator
#print axioms fraction_nn
#print axioms fraction_le
#print axioms measured_limit
#print axioms measured_eq
#print axioms fraction_limit

end YMCS.Marked.InfiniteBox.Mass
