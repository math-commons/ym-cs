import MultipleCone

/-!
# A uniform positive vacuum margin on the stationary cone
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

lemma cone_closed (A : CommonTime.Flow E) (φ : StateWord → E) :
    IsClosed {v : fixedSpace A | Cone A φ v} := by
  change IsClosed {v : fixedSpace A | ∀ u, 0 ≤ ⟪(v:E),state A φ u⟫_ℂ}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const
    (continuous_subtype_val.inner continuous_const)

lemma cone_at_unit (g : Theory l A φ) : Cone A φ (φ empty) := by
  intro u
  rw [state_coord g,Complex.nonneg_iff]
  exact ⟨sq_nonneg _,rfl⟩

lemma margin (p : Scalar l r) (g : Theory l A φ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : E, v ∈ fixedSpace A → Cone A φ v → ‖v‖ = 1 →
      δ ≤ (⟪v,φ empty⟫_ℂ).re := by
  haveI := (FourStrip.dimension p g).1
  let V := Metric.sphere (0:fixedSpace A) 1 ∩ {v : fixedSpace A | Cone A φ v}
  have o : V.Nonempty := by
    refine ⟨⟨φ empty,(fixed_iff _).mpr g.vacuum.2⟩,?_,cone_at_unit g⟩
    rw [Metric.mem_sphere,dist_zero_right]
    exact g.vacuum.1
  have h : IsCompact V := (isCompact_sphere _ _).inter_right (cone_closed A φ)
  have c : Continuous (fun v : fixedSpace A => (⟪(v:E),φ empty⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.inner continuous_const)
  obtain ⟨v,⟨k,i⟩,u⟩ := h.exists_isMinOn o c.continuousOn
  refine ⟨(⟪(v:E),φ empty⟫_ℂ).re,?_,fun y j b a =>
    @u ⟨y,j⟩ ⟨by rw [Metric.mem_sphere,dist_zero_right];exact a,b⟩⟩
  have y := i rightUnit
  rw [empty_state g,Complex.nonneg_iff] at y
  refine y.1.lt_of_ne fun d => ?_
  have w := faithful g v.property i (Complex.ext d.symm y.2.symm)
  rw [Metric.mem_sphere,dist_zero_right] at k
  change ‖(v:E)‖ = 1 at k
  rw [w,norm_zero] at k
  exact zero_ne_one k

lemma cone_scale {x : E} (h : Cone A φ x) {t : ℝ} (o : 0 ≤ t) :
    Cone A φ ((t:ℂ) • x) := by
  intro y
  rw [inner_smul_left,Complex.conj_ofReal]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨o,rfl⟩) (h y)

def Bounded (A : CommonTime.Flow E) (φ : StateWord → E) (K : ℝ) :=
  0 < K ∧ ∀ u, ‖state A φ u‖ ≤ K*‖run φ u‖^2

theorem bounded (p : Scalar l r) (g : Theory l A φ) : ∃ K, Bounded A φ K := by
  obtain ⟨δ,o,h⟩ := margin p g
  refine ⟨δ⁻¹,inv_pos.mpr o,fun u => ?_⟩
  by_cases e : state A φ u = 0
  · rw [e,norm_zero]; positivity
  have j := norm_pos_iff.mpr e
  have y : Cone A φ (state A φ u) := fun v => positive p g v u
  have x : state A φ u ∈ fixedSpace A := form_fixed _ _ _ _
  have k := h _ (Submodule.smul_mem _ _ x)
    (cone_scale y (inv_pos.mpr j).le)
    (by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr j),
      inv_mul_cancel₀ j.ne'])
  rw [inner_smul_left,Complex.conj_ofReal,← inner_conj_symm _ (φ empty),state_coord g,
    Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re] at k
  rw [le_inv_mul_iff₀ o]
  rw [le_inv_mul_iff₀ j] at k
  rw [mul_comm];exact k

#print axioms cone_closed
#print axioms cone_at_unit
#print axioms margin
#print axioms cone_scale
#print axioms bounded

end YMCS.Marked.InfiniteBox.Multiples
