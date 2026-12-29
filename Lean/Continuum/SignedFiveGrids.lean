import SignedFiveCompatible
import CloverShellCascadeChoice
/-! Both limiting filters eventually use actual blocks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

def Fits (o : ℕ+) (N : Shape) := ∃ M, N = Cells.fine o M

lemma fits_of_dvd (h : ∀ i, o.val ∣ (N i).val) : Fits o N := by
  let M : Shape := fun i => ⟨(N i).val / o.val,
    Nat.div_pos (Nat.le_of_dvd (N i).property (h i)) o.property⟩
  exact ⟨M,funext fun i => PNat.eq (Nat.mul_div_cancel' (h i)).symm⟩

lemma fits_one (N : Shape) : Fits 1 N := fits_of_dvd fun _ => one_dvd _

lemma fits_first (m : 1 < o.val) (v : 0 < θ) (L : Period) :
    ∀ᶠ q in aligned o θ L, Fits o q.sides := by
  have d : ∀ᶠ q in aligned o θ L, Divisible o θ q :=
    tendsto_principal.mp (tendsto_id.mono_left (show aligned o θ L ≤
      Filter.principal {q | Divisible o θ q} from inf_le_right))
  have w : aligned o θ L ≤ approach (thermalNode (R := 1)) L := inf_le_left
  filter_upwards [d,((depth_grows m v L).eventually (eventually_ge_atTop 1)).filter_mono w]
    with q u b
  exact fits_of_dvd fun i => dvd_trans (dvd_pow_self _ (show gridDepth o.val θ q ≠ 0 by omega)) (u i)

lemma fits_products (m : 1 < o.val) (v : 0 < θ) (X : Samples n) :
    ∀ᶠ a in strideNode (blockPower o.val θ) univ X, Fits o a.grid.sides := by
  let G := strideNode (blockPower o.val θ) univ X
  have x := (grid_tends X).mono_left (stride_le (blockPower o.val θ) univ X)
  filter_upwards [x.eventually ((depth_grows m v X.1).eventually (eventually_ge_atTop 1)),
    on_stride (tendsto_id : Tendsto id G (strideNode (blockPower o.val θ) univ X))]
    with a b d
  exact fits_of_dvd fun i => dvd_trans (dvd_pow_self _
    (show gridDepth o.val θ a.grid ≠ 0 by omega)) (d i (mem_univ i))

theorem core_criterion (k : ℤ) (p : 0 < τ) (m : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    {g r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    FixedTorusLimit g k r ↔
      SelectedFirst o θ k.natAbs (chooseCore o p) (chooseCore 1 p) ∧
      SelectedProducts o θ k.natAbs (chooseCore o p) :=
  chosen_limit k (reliable_core o _ p) (reliable_core 1 _ p) m a b hg hr

end YMCS.Marked.Shell.LocalPhase
end
