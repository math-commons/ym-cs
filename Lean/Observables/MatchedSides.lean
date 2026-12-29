import CalibratedSplit

/-!
# An explicit spacing sequence triples the spatial counts exactly
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}

def spacing (L : ℝ) (i : ℕ) := L/((i:ℝ)+5/6)

lemma spacing_pos (u : 0 < L) (i : ℕ) : 0 < spacing L i := by
  unfold spacing
  positivity

lemma spacing_limit (u : 0 < L) : Tendsto (spacing L) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_const_nhds.div_atTop ?_,Eventually.of_forall (spacing_pos u)⟩
  exact tendsto_atTop_mono (fun n : ℕ => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 5/6) :
    (n:ℝ) ≤ (n:ℝ)+5/6)) tendsto_natCast_atTop_atTop

lemma single_ticks (u : 0 < L) (i : ℕ) : ticksAt (spacing L) L 1 i = i+1 := by
  change ⌊1*L/spacing L i⌋₊+1 = i+1
  rw [one_mul,spacing,div_div_eq_mul_div,mul_div_cancel_left₀ _ u.ne']
  apply congrArg Nat.succ
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

lemma triple_ticks (u : 0 < L) (i : ℕ) : ticksAt (spacing L) L 3 i = 3*(i+1) := by
  change ⌊3*L/spacing L i⌋₊+1 = 3*(i+1)
  have h : ⌊3*L/spacing L i⌋₊ = 3*i+2 := by
    rw [Nat.floor_eq_iff (by have := spacing_pos u i;positivity)]
    push_cast
    unfold spacing
    rw [div_div_eq_mul_div]
    constructor <;> field_simp <;> linarith
  rw [h]
  omega

lemma triple_price (q : 0 < n) (c : ℝ) :
    Strip.Cutoff.price (3*n) (3*n) c = 9*Strip.Cutoff.price n n c := by
  rw [Strip.Cutoff.price,Strip.Cutoff.price,Bridge.Chart.count_three,Bridge.Chart.count_three]
  change (↑(Bridge.Chart.length 1).val:ℝ)*(Bridge.Chart.length (3*n)).val *
    (Bridge.Chart.length (3*n)).val*c =
    9 * ((↑(Bridge.Chart.length 1).val:ℝ)*(Bridge.Chart.length n).val *
    (Bridge.Chart.length n).val*c)
  rw [length_val (by positivity : 0 < 3*n),length_val q]
  push_cast
  ring

#print axioms spacing_pos
#print axioms spacing_limit
#print axioms single_ticks
#print axioms triple_ticks
#print axioms triple_price

end YMCS.Five.Exterior.Slab.AlongTime
