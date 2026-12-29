import ChoiceBound

/-!
# Every pointwise cluster law is normalized and reflection positive
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

def Converges (J : Filter ι) (G : ι → StateWord → ℂ) (χ : StateWord → ℂ) :=
  ∀ x, Tendsto (fun i => G i x) J (𝓝 (χ x))

def reflection (χ : StateWord → ℂ) (x y : StateWord) :=
  InfiniteBox.sign y.data * χ (cardPair x y)

lemma Schedule.pair (h : Schedule J B₀ N₀ τ) (l : ℕ) (x y : StateWord) :
    ∀ᶠ i in J, atTime l (B₀ i) (pair x.data y.data) (τ i) =
      observations l B₀ τ i (cardPair x y) := by
  have a := h.translate l (pair_inj x.upper y.upper) (clock (((Multiples.room y).choose:ℝ)/3))
  simp only [observations,law,cardPair,FourStrip.panel,NNReal.coe_zero,move_zero]
  exact a

lemma Schedule.positive (h : Schedule J B₀ N₀ τ) (l : ℕ) (R : Fin m → StateWord) :
    ∀ᶠ i in J, formPositive (fun j k => reflection (observations l B₀ τ i) (R j) (R k)) := by
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun k =>
    h.pair l (R j) (R k),eventually_all.mpr fun j => late_separated h.1 (R j).upper.1,
    h.1.1.eventually (eventually_gt_atTop 0),h.2,
    h.1.1.eventually (eventually_all.mpr fun j => upper_fits (R j).upper)] with i w a b t z
  have y (j) : Forward (B₀ i).x (B₀ i).y (R j).data := ⟨a j,(R j).upper.2⟩
  simp only [reflection,← w]
  cases k : τ i with
  | none => exact Cylinder.positive (S:=B₀ i) l (fun j => (R j).data) y
  | some T =>
    rw [k] at t
    change 2*(N₀ i:ℝ) ≤ T at t
    have p : 0 < T/2 := half_pos (lt_of_lt_of_le (by positivity) t)
    have u (j) : Within (B₀ i) (R j).data (T/2) := by
      refine ⟨p,y j,fun k => ?_⟩
      have d := (z j k).2
      push_cast at d
      linarith
    have e := fixed_form (S:=B₀ i) l p (fun j => (R j).data) u
    unfold Cylinder.Base.period at e
    rw [mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0)] at e
    exact e

lemma Converges.positive [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (R : Fin m → StateWord) :
    0 ≤ FourStrip.contract c₀ c₀ (fun i j => reflection χ (R i) (R j)) :=
  positive_limit (h.positive l R) (fun i j => (g (cardPair (R i) (R j))).const_mul _) c₀

#print axioms Schedule.pair
#print axioms Schedule.positive
#print axioms Converges.positive

end YMCS.Marked.InfiniteBox.Choice
