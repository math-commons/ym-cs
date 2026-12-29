import TimeCoordinate

/-!
# A telescoping path through the insertion times
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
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

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}
variable {S : Fin m → Bool} {d : I → ℝ}

variable {b₀ : Fin m → ℤ} {o : Fin m}

open Asymptotics

abbrev Times (m : ℕ) := Fin m → ℝ

def vary (P : Plan m) (x : Times m) : Plan m :=
  ⟨P.labels,fun j i => P.pos j i + if i = 2 then x j else 0⟩

def region (J : Finset (Fin m)) (v : Times m × Times m) : Times m :=
  fun j => if j ∈ J then v.1 j else v.2 j

lemma region_limit (P : Plan m) (J : Finset (Fin m)) (j : Fin m) (i : Axis) :
    Tendsto (fun v => (vary P (region J v)).pos j i) (𝓝 (0,0)) (𝓝 (P.pos j i)) := by
  have w : Continuous (fun v => (vary P (region J v)).pos j i) := by
    simp only [vary,region]
    split
    · split <;> fun_prop
    fun_prop
  simpa [vary,region] using w.tendsto (0,0)

lemma region_insert (P : Plan m) {J : Finset (Fin m)} (o : Fin m) (h : o ∉ J)
    (v : Times m × Times m) :
    group (vary P (region J v)) (alone o) ((v.1-v.2) o) = vary P (region (insert o J) v) := by
  simp only [group,vary]
  congr 1
  funext j i
  by_cases g : j = o
  · subst j
    by_cases d : i = 2 <;> simp [alone,region,d,h]
  simp [alone,region,g]

lemma coord_limit (o : Fin m) :
    Tendsto (fun v : Times m × Times m => (v.1-v.2) o) (𝓝 (0,0)) (𝓝 0) := by
  have w : Continuous (fun v : Times m × Times m => (v.1-v.2) o) := by fun_prop
  simpa using w.tendsto (0,0)

def gradient (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (X Y T : ℝ) (P : Plan m) :
    Times m →L[ℝ] ℝ :=
  ∑ j, speed π₀ l X Y T P (alone j) • (ContinuousLinearMap.proj j : Times m →L[ℝ] ℝ)

lemma gradient_apply (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (X Y T : ℝ) (P : Plan m) (v : Times m) :
    gradient π₀ l X Y T P v = ∑ j, speed π₀ l X Y T P (alone j) * v j := by
  simp [gradient]

#print axioms region_limit
#print axioms region_insert
#print axioms coord_limit
#print axioms gradient_apply

end YMCS.Marked.InfiniteBox.Cylinder.Motion
