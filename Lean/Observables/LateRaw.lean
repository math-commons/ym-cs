import LateCenter

/-!
# A change of length costs only the connected reflected norm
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

variable {J₀ : Fin m → Site (rect a b r r)}
theorem time_connected {D : Fin m → Site (rect a b r s)}
    (h : ∀ j, LengthChange.Match (J₀ j) (D j)) (g : ∀ j, margin r 2 (J₀ j))
    (w : Mesh 1) (l : ℕ) (P : Plan m) :
    ‖Torus.moment w.a (beta 1 w.a) l w.ref P.labels D -
      Torus.moment w.a (beta 1 w.a) l w.ref P.labels J₀‖^2 ≤
      (normSq w l P J₀ - ‖Torus.moment w.a (beta 1 w.a) l w.ref P.labels J₀‖^2) *
        LengthChange.price (beta 1 w.a) l a b r s := by
  let F := piece w l P.labels J₀ {base}
  let Q := pack w l P.labels J₀ {base}
  let z := expectation (beta 1 w.a) l Q
  have c : Continuous F := (cont ..).comp fill_cont
  have v := LengthChange.change_bound (held w) l a b r s (fun U => F U-z) (c.sub continuous_const)
  have j := early_pack (LengthChange.count a b r r) g base_front w l P.labels
  have t := change_center (held w) (l:ℤ) j.1
  have e : LengthChange.square (LengthChange.count a b r r) (beta 1 w.a) l
      (fun U => F U-z) = normSq w l P J₀ - ‖avg w l P.labels J₀ {base}‖^2 :=
    (square_identify _ _ _ _ _ (fun U => congrArg (· - z) (j.2 U))).trans t
  erw [changed_average (held w) l a b r s c z,changed_average (held w) l a b r r c z,
    sub_sub_sub_cancel_right,e] at v
  unfold F at v
  rw [same_base h g,same_base (D:=J₀) (fun _ => ⟨rfl,rfl,rfl⟩) g,base_eq,base_eq] at v
  exact v

#print axioms time_connected

end YMCS.Marked.InfiniteBox.Cylinder
