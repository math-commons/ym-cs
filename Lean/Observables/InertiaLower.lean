import InertiaBasis

/-!
# Late time shifts realize the whole stationary dimension
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Inertia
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

open Space Mass
variable {L₀ L₁ : TableOf m} {δ : ℝ} {W : Fin m → StateWord}

variable [CompleteSpace E]

lemma late_vector (g : Theory l A φ) (v : 0 < ν) (q : Gap A ν) (x : StateWord) (j : ℕ) :
    Tendsto (fun n : ℕ => φ (advance (advance x n) j)) atTop (𝓝 (vacuumPart A (φ x))) := by
  have t := (time_limit v q (-(j:ℝ)) (φ x)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine t.congr fun n => ?_
  simp only [Function.comp_apply,sub_neg_eq_add,advance_add,← g.shifts.2]
  congr 2
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  simp

lemma late_table (g : Theory l A φ) (v : 0 < ν) (q : Gap A ν) (W : Fin m → StateWord)
    (j : ℕ) (i k : Fin m) :
    Tendsto (fun n : ℕ => atShift l (fun a => advance (W a) n) j i k) atTop
      (𝓝 (gramOf (fun a => vacuumPart A (φ (W a))) i k)) := by
  refine ((late_vector g v q (W k) j).inner (late_vector g v q (W i) j) (𝕜:=ℂ)).congr ?_
  intro n
  exact g.products.inner _ _

theorem lower_real (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ)
    (a : m ≤ Module.finrank ℂ (fixedSpace A)) :
    ∃ W : Fin m → StateWord, Test l μ W := by
  obtain ⟨W,b⟩ := selection g a
  obtain ⟨_,_,p,d⟩ := scalar_gap s
  have e := (strict_gram v b).stable (δ₀:=fun _ => 0)
    (X₁:=fun n : ℕ => atShift l (fun j => advance (W j) n) 0)
    (X₂:=fun n : ℕ => atShift l (fun j => advance (W j) n) 1)
    tendsto_const_nhds (late_table g p (d g) W 0) (late_table g p (d g) W 1)
  obtain ⟨n,t⟩ := e.exists
  exact ⟨_,t⟩

#print axioms late_vector
#print axioms late_table
#print axioms lower_real

end YMCS.Marked.InfiniteBox.Inertia
