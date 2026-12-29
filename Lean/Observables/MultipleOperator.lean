import MultipleDual

/-!
# The bounded operator associated to a stationary coordinate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}

def Represents (A : CommonTime.Flow E) (φ : StateWord → E) (R : E →L[ℂ] E →L[ℂ] E) :=
  ∀ (b : E) (u v : Packet), ⟪run φ u,R b (run φ v)⟫_ℂ = ⟪form A φ u v,b⟫_ℂ

lemma one_action (p : Scalar l r) (g : Theory l A φ) (h : Bounded A φ K) (b : E) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ K*‖b‖ ∧ ∀ u v, ⟪run φ u,T (run φ v)⟫_ℂ = ⟪form A φ u v,b⟫_ℂ := by
  have j := h.1
  have i (u : Packet) : LinearRead (fun v => ⟪form A φ u v,b⟫_ℂ) :=
    ⟨fun x y => by simp only [add_right,_root_.inner_add_left],
      fun c x => by simp only [scale_right,inner_smul_left,starRingEnd_self_apply]⟩
  have y (u v : Packet) : ‖⟪form A φ u v,b⟫_ℂ‖ ≤ K*‖b‖*‖run φ u‖*‖run φ v‖ :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (mixed p g h u v) (norm_nonneg _)).trans_eq (by ring))
  choose S k e using fun u => reading (i u) (show 0 ≤ K*‖b‖*‖run φ u‖ by positivity) (y u)
  have a (u v) : S (.plus u v) = S u + S v := by
    apply run_ext g
    intro x
    rw [e,add_left,_root_.inner_add_left,_root_.inner_add_left,e,e]
  have d (c : ℂ) (u) : S (.weight c u) = c • S u := by
    apply run_ext g
    intro x
    rw [e,scale_left,inner_smul_left,inner_smul_left,e]
  obtain ⟨T,t,w⟩ := extend_action g S a d (by positivity) k
  exact ⟨T,t,fun u v => (w u _).trans (e u v)⟩

omit [CompleteSpace E] in
lemma op_ext (g : Theory l A φ) {X Y : E →L[ℂ] E}
    (e : ∀ u v, ⟪run φ u,X (run φ v)⟫_ℂ = ⟪run φ u,Y (run φ v)⟫_ℂ) : X = Y := by
  have d : DenseRange (run φ) := run_dense g
  apply ContinuousLinearMap.ext
  intro x
  exact d.induction_on x (isClosed_eq X.continuous Y.continuous) fun v =>
    test_ext g (fun w => e (.atom w) v)

theorem representation (p : Scalar l r) (g : Theory l A φ) :
    ∃ R, Represents A φ R := by
  obtain ⟨K,h⟩ := bounded p g
  choose T k e using one_action p g h
  let L : E →ₗ[ℂ] E →L[ℂ] E := {
    toFun := T
    map_add' := fun a b => op_ext g (fun u v => by
      change _ = ⟪run φ u,T a (run φ v)+T b (run φ v)⟫_ℂ
      rw [e,_root_.inner_add_right,_root_.inner_add_right,e,e])
    map_smul' := fun a b => op_ext g (fun u v => by
      change _ = ⟪run φ u,a • T b (run φ v)⟫_ℂ
      rw [e,inner_smul_right,inner_smul_right,e]) }
  exact ⟨L.mkContinuous K k,e⟩

#print axioms one_action
#print axioms op_ext
#print axioms representation

end YMCS.Marked.InfiniteBox.Multiples
