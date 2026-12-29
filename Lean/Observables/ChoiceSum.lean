import QuantizedExact

/-!
# One common time comparison for a whole linear combination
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

open Torus.Bridge.Strip

lemma change_sum {β : ℝ} {Q : Fin m → Port a b r → ℂ} (q : ∀ i, Continuous (Q i))
    (l s : ℕ) (c : Fin m → ℂ) :
    LengthChange.avg (count a b r s) β l (FourStrip.total c Q) =
      ∑ i, c i * LengthChange.avg (count a b r s) β l (Q i) := by
  let e := count a b r s
  have t : Continuous (LengthChange.front (N:=rect a b r s) e) := by
    have j : Continuous (fun a : Ribbon (rect a b r s) (r+1+s) =>
        left (m:=r) (n:=s) rfl (openAt a)) := by unfold left openAt;fun_prop
    exact j.comp (slices_cont e)
  have y (i : Fin m) : Continuous (fun U => c i * Q i (LengthChange.front (N:=rect a b r s) e U)) :=
    continuous_const.mul ((q i).comp t)
  exact (sum_mean β (l:ℤ) _ y).symm.trans (sum_congr rfl fun i _ =>
    Shell.LocalPhase.expect_factor β l (fun U => Q i (LengthChange.front (N:=rect a b r s) e U)) (c i))

lemma change_square {β : ℝ} {Q : Fin m → Port a b r → ℂ}
    {G : Fin m → Torus.Field (rect a b r r) → ℂ} (l : ℕ)
    (q : ∀ i, Continuous (G i)) (h : ∀ i U, Q i (FourStrip.start U) = G i U)
    (c : Fin m → ℂ) :
    square (count a b r r) β l (FourStrip.total c Q) =
      (FourStrip.contract c c (fun i j => innerRP β l (G i) (G j))).re := by
  rw [← FourStrip.total_inner β l q q]
  exact square_identify _ _ _ _ _ (fun U => sum_congr rfl fun i _ => congrArg (c i * ·) (h i U))

#print axioms change_sum
#print axioms change_square

end YMCS.Marked.InfiniteBox.Choice
