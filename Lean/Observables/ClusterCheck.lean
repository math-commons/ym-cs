import ClusterTest

/-!
# Centered test on any common lattice family tracking separated products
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

def statistic (l : ℕ) (μ : ℝ) (w : Trial) :=
  checkValue μ (response l (word w)) (plane l (word w).data)

theorem nonunique (s : Scalar l r) (g : Theory l A φ) (v : 0 < μ) (d : Gap A μ) :
    ¬ UniqueVacuum A φ ↔ ∃ w : Trial, 0 < statistic l μ w := by
  rw [← and_iff_left d (a:=UniqueVacuum A φ),← ratio_iff s g v]
  simp only [Ratio,not_forall,not_le,statistic,checkValue,sub_pos]
  rfl

def amount (l : ℕ) (u : ℕ → Trial) (μ : ℝ) :=
  ceilingOf (fun j => statistic l μ (u j))

theorem amount_zero {u : ℕ → Trial} (a : Function.Surjective u) :
    amount l u μ = 0 ↔ Ratio l μ := by
  constructor
  · intro q w
    obtain ⟨j,rfl⟩ := a w
    exact le_of_not_gt fun e => q.not_gt ((ceiling_pos _).mpr ⟨j,sub_pos.mpr e⟩)
  intro q
  apply le_antisymm _ (ceiling_nn _)
  refine le_of_not_gt fun b => ?_
  obtain ⟨j,e⟩ := (ceiling_pos _).mp b
  exact (q (u j)).not_gt (sub_pos.mp e)

def trialMean (l : ℕ) (x : StateWord) (w : Mesh 1) :=
  Torus.reading 1 l x.data.labels (roundedObservation w x.data.pos)

def finiteCheck (l : ℕ) (u : ℕ → Trial) (μ : ℝ) (w : Mesh 1) (n : ℕ) :=
  Mass.scan n fun j => checkValue μ (Mass.lattice l (word (u j)) w) (trialMean l (word (u j)) w)

variable {ι : Type*} {J : Filter ι} {N₀ : ι → ℕ} {B₀ : ι → Mesh 1}

theorem finite_limit (q : TracksPlane l J B₀) (v : Tendsto N₀ J atTop)
    (u : ℕ → Trial) (μ : ℝ) :
    Tendsto (fun i => finiteCheck l u μ (B₀ i) (N₀ i)) J (𝓝 (amount l u μ)) := by
  refine scan_limit (a:=fun i j => checkValue μ (Mass.lattice l (word (u j)) (B₀ i))
    (trialMean l (word (u j)) (B₀ i))) v ?_
  intro j
  exact check_limit (b:=fun i => Mass.lattice l (word (u j)) (B₀ i)) μ
    (q.single _) (q _ (word (u j)).upper.1)

theorem finite_iff [J.NeBot] (q : TracksPlane l J B₀) (s : Scalar l r)
    (v : Tendsto N₀ J atTop) {u : ℕ → Trial} (a : Function.Surjective u) (p : 0 < μ) :
    Tendsto (fun i => finiteCheck l u μ (B₀ i) (N₀ i)) J (𝓝 0) ↔ ProductLaw l μ := by
  rw [← ratio_product s p,← amount_zero a]
  exact ⟨tendsto_nhds_unique (finite_limit q v u μ),fun e => e ▸ finite_limit q v u μ⟩

#print axioms nonunique
#print axioms amount_zero
#print axioms finite_limit
#print axioms finite_iff

end YMCS.Marked.InfiniteBox.Space
