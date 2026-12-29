import FourthTenth
import InertiaFinite
import ElementaryOneTest

/-!
# The rank-one scalar hypothesis is equivalent to ninety percent purity at one size
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Ninety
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

open Five.Exterior.Slab Five.Exterior.Slab.Reading
open FiniteRead (deficit deficit_limit threshold threshold_limit strict_small)
open Mass (TracksPlane)
variable {ι : Type} {J₀ : Filter ι} {B₀ : ι → Mesh 1}

def Square (l n : ℕ) :=
  0 < n ∧ ∃ᶠ w in BoxControl.fine, deficit l 1 n w ≤ 1/10

theorem Square.certified (h : Square l n) :
    Certified l (Fourth.rate (unitSize n) 21 (26757238836/10^30)) := by
  obtain ⟨q,b⟩ := h
  obtain ⟨Z,r,f⟩ := Stress.actual (l:ℤ)
  have c : 0 < unitSize n := by unfold unitSize;positivity
  have e := le_of_tendsto_of_frequently (deficit_limit f one_pos q) b
  have i : reduced (Stress.rect Z) 1 = Stress.rect Z := by funext x y z;simp [reduced]
  rw [i] at e
  exact (Fourth.at_1_10.start r.trace c e).certify r f

theorem late (s : Scalar l 1) : ∀ᶠ n in atTop, Square l n := by
  obtain ⟨P,z,d,μ,f,i,j,p,a⟩ := s
  obtain rfl : d = 1 := by omega
  filter_upwards [strict_small i p a, (threshold_limit 1 p).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/10)),eventually_gt_atTop 0] with n x y k
  refine ⟨k,?_⟩
  haveI := BoxControl.fine_live
  exact ((deficit_limit f i k).eventually (gt_mem_nhds (x.trans y))).frequently.mono
    fun _ t => le_of_lt t

theorem square_iff (l : ℕ) : (∃ n, Square l n) ↔ Scalar l 1 :=
  ⟨fun ⟨_,a⟩ => a.certified.2.1,fun h => (late h).exists⟩

#print axioms Square.certified
#print axioms late
#print axioms square_iff

end YMCS.Marked.InfiniteBox.Ninety
