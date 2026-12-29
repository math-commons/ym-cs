import TimeRoomPhysical

/-!
# Removing the choice of time origin from the difference limits
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Interior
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

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Response (curve)

def slide (E : Coordinates m) (b : Period) : Coordinates m :=
  fun w j i => E w j i + ⌊b i/w.a⌋

lemma tracked (e : Tracks P E) (b : Period) : Tracks (shift P b) (slide E b) := by
  intro j i
  refine ((e j i).add (round_limit (b i))).congr fun w => ?_
  simp only [slide,Int.cast_add,mul_add]

lemma slid (E : Coordinates m) (P : Plan m) (l : ℕ) (A B : Beam)
    (b : Period) (w : Mesh 1) (j : ℕ) :
    readAt l A B P E w j = readAt l A B (shift P b) (slide E b) w j := by
  unfold readAt lattice
  rw [moment_shift _ _ _ _ (fun i => (⌊b i/w.a⌋ : ℤ) : Site (dim j (A.len w) (B.len w)))]
  simp only [slide,shift,Int.cast_add]
  rfl

lemma relocated (h : Clear P (cell T A.size B.size)) {b : Period}
    (d : ∀ j, 0 < P.pos j 2 + b 2 ∧ P.pos j 2 + b 2 < T)
    (l : ℕ) (π₀ : ℂ →L[ℝ] ℝ) :
    curve π₀ l A.size B.size (shift P b) =ᶠ[𝓝 T] curve π₀ l A.size B.size P := by
  obtain ⟨R,y,s⟩ := fit ((shift_clear _ b _).mpr h) d
  filter_upwards [lt_mem_nhds s] with t g
  exact congrArg π₀ (translation l ((shift_clear _ _ _).mp (y.clear g)) b).symm

theorem translated (l : ℕ) (h : Clear P (cell T A.size B.size)) {b : Period}
    (d : ∀ j, 0 < P.pos j 2 + b 2 ∧ P.pos j 2 + b 2 < T)
    (e : Tracks P E) (p : ∀ z, |π₀ z| ≤ ‖z‖) : Orders π₀ l A B P E T := by
  obtain ⟨R,y,s⟩ := fit ((shift_clear _ b _).mpr h) d
  have k := relocated h d l π₀
  intro j
  obtain ⟨u,v⟩ := y.orders (tracked e b) l p s j
  rw [k.iteratedDeriv_eq (j+1)] at u
  refine ⟨u.congr_of_eventuallyEq (k.iteratedDeriv j).symm,fun M a => ?_⟩
  rw [← k.iteratedDeriv_eq j]
  refine (v M a).congr fun w => ?_
  simp_rw [← slid E P l A B b w]

#print axioms tracked
#print axioms slid
#print axioms relocated
#print axioms translated

end YMCS.Marked.InfiniteBox.Cylinder.Interior
