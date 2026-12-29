import MultipleError

/-!
# Retaining stationary data along sequences of approximate transfer vectors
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
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

structure RealizesAt (A : CommonTime.Flow E) (φ : StateWord → E)
    (t : ℝ≥0) (a : ℝ) (b : E) (f : ℕ → Packet) : Prop where
  limit : Tendsto (fun n => state A φ (f n)) atTop (𝓝 b)
  small : Tendsto (fun n => ‖deviation A t a (run φ (f n))‖) atTop (𝓝 0)

def Reaches (A : CommonTime.Flow E) (φ : StateWord → E) (t : ℝ≥0) (a : ℝ) (b : E) :=
  ∃ f, RealizesAt A φ t a b f

lemma RealizesAt.norm (g : Theory l A φ) (h : RealizesAt A φ t₀ α b₀ f₁) :
    Tendsto (fun n => ‖run φ (f₁ n)‖) atTop (𝓝 (√(⟪φ empty,b₀⟫_ℂ).re)) := by
  have i := (Complex.continuous_re.tendsto _).comp
    ((tendsto_const_nhds (x:=φ empty)).inner h.limit (𝕜:=ℂ))
  apply i.sqrt.congr
  intro n
  simp only [Function.comp_apply,state_coord g,Complex.ofReal_re,sqrt_sq (norm_nonneg _)]

lemma Reaches.cone (p : Scalar l r) (g : Theory l A φ) (h : Reaches A φ t₀ α b₀) :
    Cone A φ b₀ := by
  obtain ⟨f,v⟩ := h
  intro u
  exact ge_of_tendsto (v.limit.inner tendsto_const_nhds)
    (Eventually.of_forall fun _ => positive p g _ _)

lemma Reaches.fixed (h : Reaches A φ t₀ α b₀) : invariant A b₀ := by
  obtain ⟨f,v⟩ := h
  exact (fixed_iff _).mp ((fixed_closed A).mem_of_tendsto v.limit
    (Eventually.of_forall fun _ => form_fixed _ _ _ _))

lemma Reaches.approx (p : Scalar l r) (g : Theory l A φ) (h : Reaches A φ t₀ α b₀)
    (d : b₀ ≠ 0) : SpectralPair.Approx A t₀ α := by
  by_contra i
  obtain ⟨δ,j,_,e⟩ := SpectralPair.no_approx i
  obtain ⟨K,k⟩ := bounded p g
  obtain ⟨f,w⟩ := h
  have z : δ^2*‖b₀‖ ≤ K*0^2 := by
    refine le_of_tendsto_of_tendsto (w.limit.norm.const_mul _) ((w.small.pow 2).const_mul _)
      (Eventually.of_forall fun n => ?_)
    exact (mul_le_mul_of_nonneg_left (k.2 (f n)) (sq_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (e _) k.1.le)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at z
  exact (mul_pos (sq_pos_of_pos j) (norm_pos_iff.mpr d)).not_ge z

def slack (n : ℕ) := 1 / ((n:ℝ)+1)

lemma slack_pos (n : ℕ) : 0 < slack n := by unfold slack; positivity

lemma vanishes : Tendsto slack atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms RealizesAt.norm
#print axioms Reaches.cone
#print axioms Reaches.fixed
#print axioms Reaches.approx
#print axioms slack_pos
#print axioms vanishes

end YMCS.Marked.InfiniteBox.Multiples
