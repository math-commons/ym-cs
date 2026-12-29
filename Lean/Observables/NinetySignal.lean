import NinetySquare

/-!
# Three signed two-point readings on one growing lattice family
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

def read (l : ℕ) (P : Plan 2) (w : Mesh 1) :=
  (Torus.reading 1 l P.labels (roundedObservation w P.pos)).re

def signalAt (l : ℕ) (w : Mesh 1) :=
  read l (nearPair false) w - read l (farPair false) w + read l (nearPair true) w

def Seen (l : ℕ) (J : Filter ι) (B : ι → Mesh 1) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ i in J, δ ≤ signalAt l (B i)

lemma read_limit (q : TracksPlane l J₀ B₀) {P : Plan 2} (h : Valid P) :
    Tendsto (fun i => read l P (B₀ i)) J₀ (𝓝 (plane l P).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp (q P h.1)

theorem signed_limit (q : TracksPlane l J₀ B₀) :
    Tendsto (fun i => signalAt l (B₀ i)) J₀ (𝓝 (score l)) := by
  rw [score,← signal_even,← signal_odd]
  exact ((read_limit q (near_valid false)).sub (read_limit q (far_valid false))).add
    (read_limit q (near_valid true))

theorem seen_iff [J₀.NeBot] (s : Scalar l 1)
    (a : Tendsto (fun i => (B₀ i).a) J₀ (𝓝 0)) (b : Escape J₀ (fun i => lengths (B₀ i))) :
    Seen l J₀ B₀ ↔ Survives l := by
  rw [Elementary.three_iff s]
  have v := signed_limit (Mass.arbitrary_paths s a b)
  refine ⟨fun ⟨_,p,q⟩ => p.trans_le (ge_of_tendsto_of_frequently v q),fun h => ?_⟩
  exact ⟨_,half_pos h,(v.eventually (lt_mem_nhds (half_lt_self h))).frequently.mono
    fun _ e => le_of_lt e⟩

theorem joint_iff [J₀.NeBot] (l : ℕ)
    (a : Tendsto (fun i => (B₀ i).a) J₀ (𝓝 0)) (b : Escape J₀ (fun i => lengths (B₀ i))) :
    (∃ n, Square l n ∧ Seen l J₀ B₀) ↔ Scalar l 1 ∧ Survives l := by
  constructor
  · rintro ⟨n,v,q⟩
    have s := v.certified.2.1
    exact ⟨s,(seen_iff s a b).mp q⟩
  rintro ⟨s,h⟩
  obtain ⟨n,v⟩ := (late s).exists
  exact ⟨n,v,(seen_iff s a b).mpr h⟩

#print axioms read_limit
#print axioms signed_limit
#print axioms seen_iff
#print axioms joint_iff

end YMCS.Marked.InfiniteBox.Ninety
