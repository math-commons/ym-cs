import PhysicalRatio
/-!
# An independent even comparison torus with any prescribed limiting lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

def count (β x : ℝ) : ℕ+ := ⟨endIndex ⌊β*x/8⌋₊ + 1,Nat.succ_pos _⟩
def alternative (β : ℝ) (H : Period) : Shape := fun a => count β (H a)

lemma permitted (β : ℝ) (H : Period) : EvenBox (alternative β H) :=
  fun a => ⟨⌊β*H a/8⌋₊,rfl⟩

lemma near_count (p : 0 < β) (u : 0 < x) :
    x ≤ 4 / β * ((count β x).val:ℝ) ∧ 4 / β * ((count β x).val:ℝ) ≤ x + 16/β := by
  have a := Nat.floor_le (by positivity : 0 ≤ β*x/8)
  have d := Nat.lt_floor_add_one (β*x/8)
  rw [show (count β x).val = endIndex ⌊β*x/8⌋₊ + 1 from rfl,endIndex]
  push_cast
  generalize ⌊β*x/8⌋₊ = n at *
  constructor <;> field_simp <;> linarith only [a,d]

theorem provide (u : Tendsto b lmt atTop) (h : H ∈ sizes) :
    Family lmt (fun i => alternative (b i) H) b H := by
  refine ⟨h,u,Eventually.of_forall (fun _ => permitted _ _),fun a => ?_⟩
  have l := u.eventually (eventually_gt_atTop 0)
  have v : Tendsto (fun i => H a + 16 / b i) lmt (𝓝 (H a)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=H a)).add
      ((tendsto_const_nhds (x:=(16:ℝ))).div_atTop u)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (l.mono fun _ g => (near_count g (h a)).1)
    (l.mono fun _ g => (near_count g (h a)).2)

lemma small_box (a : L ∈ sizes) (e : 0 < δ) :
    ∃ H ∈ sizes, amount H / amount L < δ := by
  let H : Period := ![δ * amount L / 2,1,1]
  have q := amount_pos a
  refine ⟨H,?_,(div_lt_iff₀ q).mpr ?_⟩
  · intro i
    fin_cases i <;> simp [H]
    positivity
  rw [amount,Fin.prod_univ_three]
  change δ * amount L / 2 * 1 * 1 < _
  linarith only [mul_pos e q]

#print axioms permitted
#print axioms near_count
#print axioms provide
#print axioms small_box

end Physical

end YMCS.Marked.FiniteLevel.Flow
