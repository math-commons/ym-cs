import MultipleCross

/-!
# Representing two-slot limits by bounded Hilbert operators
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

def LinearRead (f : Packet → ℂ) :=
  (∀ u v, f (.plus u v) = f u + f v) ∧ ∀ a u, f (.weight a u) = a * f u

lemma reading {f : Packet → ℂ} (a : LinearRead f) (j : 0 ≤ K)
    (h : ∀ u, ‖f u‖ ≤ K*‖run φ u‖) :
    ∃ x : E, ‖x‖ ≤ K ∧ ∀ u, ⟪x,run φ u⟫_ℂ = f u := by
  apply Cylinder.dual_reading _ _ j
  intro y
  have e : ∃ u : Packet, Finsupp.linearCombination ℂ (run φ) y = run φ u ∧
      Finsupp.linearCombination ℂ f y = f u := by
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨.weight 0 rightUnit,by rw [map_zero,run,zero_smul],
        by rw [map_zero,a.2,zero_mul]⟩
    | add _ _ i j =>
      obtain ⟨u,b,c⟩ := i
      obtain ⟨v,d,e⟩ := j
      exact ⟨.plus u v,by rw [map_add,b,d,run],by rw [map_add,c,e,a.1]⟩
    | single u c =>
      exact ⟨.weight c u,by rw [Finsupp.linearCombination_single,run],
        by rw [Finsupp.linearCombination_single,a.2,smul_eq_mul]⟩
  obtain ⟨u,i,w⟩ := e
  rw [i,w]
  exact h u

omit [CompleteSpace E] in
lemma run_ext (g : Theory l A φ) {x y : E}
    (e : ∀ u, ⟪x,run φ u⟫_ℂ = ⟪y,run φ u⟫_ℂ) : x = y := by
  apply test_ext g
  intro w
  have b := e (.atom w)
  rw [run] at b
  rw [← inner_conj_symm,b,inner_conj_symm]

lemma extend_action (g : Theory l A φ) (S : Packet → E)
    (a : ∀ u v, S (.plus u v) = S u + S v) (b : ∀ c u, S (.weight c u) = c • S u)
    (j : 0 ≤ K) (h : ∀ u, ‖S u‖ ≤ K*‖run φ u‖) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ K ∧ ∀ u x, ⟪run φ u,T x⟫_ℂ = ⟪S u,x⟫_ℂ := by
  have i (x : E) : LinearRead (fun u => ⟪x,S u⟫_ℂ) :=
    ⟨fun u v => by simp only [a,_root_.inner_add_right],
      fun c v => by simp only [b,inner_smul_right]⟩
  have y (x : E) (u : Packet) : ‖⟪x,S u⟫_ℂ‖ ≤ K*‖x‖*‖run φ u‖ := by
    rw [mul_comm K,mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h u) (norm_nonneg _))
  choose T k e using fun x => reading (i x) (mul_nonneg j (norm_nonneg _)) (y x)
  let L : E →ₗ[ℂ] E := {
    toFun := T
    map_add' := fun x y => run_ext g (fun u => by
      rw [e,_root_.inner_add_left,_root_.inner_add_left,e,e])
    map_smul' := fun c x => run_ext g (fun u => by
      rw [e,inner_smul_left,inner_smul_left,e];rfl) }
  refine ⟨L.mkContinuous K k,ContinuousLinearMap.opNorm_le_bound _ j k,?_⟩
  intro u x
  change ⟪run φ u,T x⟫_ℂ = _
  rw [← inner_conj_symm,e,inner_conj_symm]

#print axioms reading
#print axioms run_ext
#print axioms extend_action

end YMCS.Marked.InfiniteBox.Multiples
