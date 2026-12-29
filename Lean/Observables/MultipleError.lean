import MultipleStates

/-!
# A multiplicative residual bound uniform in the two inputs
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

def err (t : ℝ≥0) (a : ℝ) (u : Packet) :=
  Packet.plus (wait t u) (.weight (-(a:ℂ)) u)

omit [CompleteSpace E] in
lemma run_err (g : Theory l A φ) (t : ℝ≥0) (a : ℝ) (u : Packet) :
    run φ (err t a u) = deviation A t a (run φ u) := by
  rw [err,run,run,neg_smul,shift_run g,SpectralPair.deviation,sub_eq_add_neg]

omit [CompleteSpace E] in
lemma split (g : Theory l A φ) (t : ℝ≥0) (a b : ℝ) (u v : Packet) :
    ∀ᶠ L in atTop, deviation A t (a*b) (run φ (far L u v)) =
      run φ (far L (err t a u) (wait t v)) + (a:ℂ) • run φ (far L u (err t b v)) := by
  filter_upwards [time_far g t u v] with L h
  rw [SpectralPair.deviation,h,err,err,far_plus_left,far_scale_left,far_plus_right,
    far_scale_right,neg_smul,neg_smul,smul_add,smul_neg,smul_smul,Complex.ofReal_mul]
  abel

lemma far_bound (p : Scalar l r) (g : Theory l A φ) (h : Bounded A φ K)
    (u v : Packet) (d : 0 < δ) :
    ∀ᶠ L in atTop, ‖run φ (far L u v)‖ ≤ K*‖run φ u‖*‖run φ v‖ + δ := by
  have i := h.1
  have j := (norm_limit p g u v).sqrt
  simp only [sqrt_sq (norm_nonneg _)] at j
  have k := (sqrt_le_iff.mpr ⟨by positivity,upper h u v⟩).trans_lt (lt_add_of_pos_right _ d)
  exact (j.eventually (gt_mem_nhds k)).mono fun _ z => z.le

def cost (A : CommonTime.Flow E) (φ : StateWord → E) (K : ℝ) (t : ℝ≥0)
    (a b : ℝ) (u v : Packet) (d : ℝ) :=
  (K * ‖deviation A t a (run φ u)‖ * ‖run φ v‖ + d) +
    |a| * (K * ‖run φ u‖ * ‖deviation A t b (run φ v)‖ + d)

theorem residual (p : Scalar l r) (g : Theory l A φ) (h : Bounded A φ K)
    (t : ℝ≥0) (a b : ℝ) (u v : Packet) (d : 0 < δ) :
    ∀ᶠ L in atTop, ‖deviation A t (a*b) (run φ (far L u v))‖ ≤ cost A φ K t a b u v δ := by
  filter_upwards [split g t a b u v,far_bound p g h (err t a u) (wait t v) d,
    far_bound p g h u (err t b v) d] with L e i j
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  rw [run_err g,shift_run g] at i
  rw [run_err g] at j
  have k := h.1
  exact add_le_add (i.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (A.contract t _) (by positivity)) _)) (mul_le_mul_of_nonneg_left j (abs_nonneg _))

#print axioms run_err
#print axioms split
#print axioms far_bound
#print axioms residual

end YMCS.Marked.InfiniteBox.Multiples
