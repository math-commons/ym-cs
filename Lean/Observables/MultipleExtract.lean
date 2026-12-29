import MultipleCombine

/-!
# Every approximate transfer value has a nonzero stationary limit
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

omit [CompleteSpace E] in
lemma near (g : Theory l A φ) (h : SpectralPair.Approx A t₀ α) (e : 0 < ε) :
    ∃ u : Packet, ‖run φ u‖ < 2 ∧ dist ‖run φ u‖ 1 < ε ∧
      ‖deviation A t₀ α (run φ u)‖ < ε := by
  obtain ⟨x,a,i⟩ := h ε e
  have b : Continuous (fun y => ‖deviation A t₀ α y‖) := by
    unfold SpectralPair.deviation; fun_prop
  have t : ∀ᶠ y in 𝓝 x, ‖y‖ < 2 ∧ dist ‖y‖ 1 < ε ∧ ‖deviation A t₀ α y‖ < ε :=
    ((continuous_norm.tendsto x).eventually (gt_mem_nhds (by rw [a]; norm_num))).and
      ((((continuous_norm.tendsto x).dist (tendsto_const_nhds (x:=(1:ℝ)))).eventually
        (gt_mem_nhds (by rw [a,dist_self]; exact e))).and ((b.tendsto x).eventually (gt_mem_nhds i)))
  obtain ⟨_,v,⟨u,rfl⟩⟩ := mem_closure_iff_nhds.mp (run_dense g x) _ t
  exact ⟨u,v⟩

lemma extract (p : Scalar l r) (g : Theory l A φ) (h : SpectralPair.Approx A t₀ α) :
    ∃ b : E, Reaches A φ t₀ α b ∧ ⟪φ empty,b⟫_ℂ = 1 := by
  choose f d i j using fun n => near g h (slack_pos n)
  have a : Tendsto (fun n => ‖run φ (f n)‖) atTop (𝓝 1) :=
    follow tendsto_const_nhds i
  have q : Tendsto (fun n => ‖deviation A t₀ α (run φ (f n))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (j n).le) vanishes
  obtain ⟨K,k⟩ := bounded p g
  haveI := (FourStrip.dimension p g).1
  let y : ℕ → fixedSpace A := fun n => ⟨state A φ (f n),form_fixed _ _ _ _⟩
  have z (n) : y n ∈ Metric.closedBall (0:fixedSpace A) (K*2^2) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (k.2 _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (d n).le _) k.1.le)
  obtain ⟨b,_,v,o,t⟩ := (isCompact_closedBall (0:fixedSpace A) _).tendsto_subseq z
  have l : Tendsto (fun n => state A φ (f (v n))) atTop (𝓝 (b:E)) :=
    (continuous_subtype_val.tendsto b).comp t
  refine ⟨b,⟨f ∘ v,l,q.comp o.tendsto_atTop⟩,?_⟩
  have u := Complex.continuous_ofReal.continuousAt.tendsto.comp ((a.comp o.tendsto_atTop).pow 2)
  rw [one_pow,Complex.ofReal_one] at u
  exact tendsto_nhds_unique ((tendsto_const_nhds (x:=φ empty)).inner l (𝕜:=ℂ))
    (u.congr fun _ => (state_coord g _).symm)

theorem all_powers (p : Scalar l r) (g : Theory l A φ) (h : SpectralPair.Approx A t₀ α)
    (i : 0 < n) : SpectralPair.Approx A t₀ (α^n) := by
  obtain ⟨R,e⟩ := representation p g
  obtain ⟨b,w,u⟩ := extract p g h
  have j : b ≠ 0 := fun z => by rw [z,inner_zero_right] at u; exact zero_ne_one u
  cases n with
  | zero => exact False.elim (lt_irrefl _ i)
  | succ m => exact powers p g e w j m

#print axioms near
#print axioms extract
#print axioms all_powers

end YMCS.Marked.InfiniteBox.Multiples
