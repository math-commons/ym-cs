import CylRankCluster

/-!
# Identifying the vacuum matrix element of a separated word
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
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

lemma pair_empty (P : Plan m) (D : Plan 0) : pair P D = P := by
  have h {α : Type} (f : Fin m → α) (g : Fin 0 → α) : Fin.append f g = f := by
    funext i
    simpa using Fin.append_left f g i
  simp only [pair,h]
  rfl

lemma plane_mean (l : ℕ) (x : StateWord) :
    InfiniteBox.kernel l x empty = plane l x.data := by
  have g : sign empty.data = 1 := by simp [sign,empty]
  rw [InfiniteBox.kernel,InfiniteBox.gram,g,one_mul]
  exact congrArg (plane l) (pair_empty x.data empty.data)

lemma limit_mean (l : ℕ) {S : Base} (x : Word S) :
    kernel l x (vacuum S) = limit l S.x S.y x.data := by
  have g : sign (vacuum S).data = 1 := by simp [sign,vacuum]
  rw [kernel,gram,g,one_mul]
  exact congrArg (limit l S.x S.y) (pair_empty x.data (vacuum S).data)

def connected (l : ℕ) (X Y : ℝ) (P : Plan m) (T : ℝ) :=
  rp l X Y P T - ‖torus l X Y P T‖^2

def fluctuation (l : ℕ) (P : Plan m) :=
  (sign P * plane l (pair P P)).re - ‖plane l P‖^2

lemma fluctuation_eq (l : ℕ) (x : StateWord) :
    fluctuation l x.data = InfiniteBox.varianceAt l x := by
  rw [InfiniteBox.varianceAt,plane_mean]
  rfl

#print axioms pair_empty
#print axioms plane_mean
#print axioms limit_mean
#print axioms fluctuation_eq

end YMCS.Marked.InfiniteBox.Cylinder
