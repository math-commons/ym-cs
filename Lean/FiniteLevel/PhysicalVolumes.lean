import PhysicalMesh
/-!
# Volume fractions and the pressure condition on every physical family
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

open SiteCut.Detour.Sharp

def V (N : Shape) := BulkFree.volume N
def fraction (N M : Shape) := V N / (V N + V M)
def amount (L : Period) := ∏ a, L a

lemma Vpos (N : Shape) : 0 < V N := by
  unfold V BulkFree.volume
  exact_mod_cast Fintype.card_pos (α:=Site N)

lemma frac_pos (N M : Shape) : 0 < fraction N M :=
  div_pos (Vpos _) (add_pos (Vpos _) (Vpos _))

lemma frac_le (N M : Shape) : fraction N M ≤ 1 :=
  (div_le_one (add_pos (Vpos _) (Vpos _))).mpr (le_add_of_nonneg_right (Vpos _).le)

lemma frac_add (N M : Shape) : fraction N M + fraction M N = 1 := by
  rw [fraction,fraction,add_comm (V M),← add_div,div_self (add_pos (Vpos _) (Vpos _)).ne']

lemma real_volume (N : Shape) (a : ℝ) :
    (∏ i, a * (N i).val) = a^3 * V N := by
  unfold V BulkFree.volume
  simp only [Site,Fintype.card_pi,ZMod.card,prod_mul_distrib,prod_const,card_univ,
    Axis,Fintype.card_fin,Nat.cast_prod]

lemma Family.volume_limit (q : Family lmt W b L) :
    Tendsto (fun i => (4 / b i)^3 * V (W i)) lmt (𝓝 (amount L)) := by
  simpa only [real_volume,amount] using tendsto_finsetProd univ (fun a _ => q.spans a)

lemma amount_pos (a : L ∈ sizes) : 0 < amount L := prod_pos fun i _ => a i

theorem Family.portion (q : Family lmt W b L) (w : Family lmt U b H) :
    Tendsto (fun i => fraction (W i) (U i)) lmt (𝓝 (amount L / (amount L + amount H))) := by
  have a := q.volume_limit
  have y := a.div (a.add w.volume_limit) (add_pos (amount_pos q.live) (amount_pos w.live)).ne'
  refine y.congr' ?_
  filter_upwards [q.good] with i e
  have g := e.2.pos
  rw [Pi.div_apply,fraction,← mul_add,mul_div_mul_left _ _ (pow_pos (div_pos (by norm_num) g) 3).ne']

lemma Family.axis (q : Family lmt W b L) :
    ∀ᶠ i in lmt, L 0 / 8 * b i ≤ ((W i 0).val:ℝ) := by
  filter_upwards [q.good,(q.spans 0).eventually (le_mem_nhds (half_lt_self (q.live 0)))]
    with i y u
  have f := y.2.pos
  field_simp at u
  linarith only [u]

lemma Family.large (q : Family lmt W b L) :
    Tendsto (fun i => V (W i)) lmt atTop := by
  apply tendsto_atTop_mono' _ _ (q.escapes.const_mul_atTop
    (div_pos (q.live 0) (by norm_num : (0:ℝ)<8)))
  filter_upwards [q.axis] with i e
  exact e.trans (axis_volume _ _)

theorem Family.prepaid (q : Family lmt W b L) : ∀ᶠ i in lmt, ready (W i) (b i) :=
  q.parity.and ((q.escapes.eventually (eventually_ge_atTop 4)).and
    (physical 0 q.escapes (div_pos (q.live 0) (by norm_num : (0:ℝ)<8)) q.axis))

#print axioms real_volume
#print axioms Family.portion
#print axioms Family.large
#print axioms Family.prepaid

end Physical

end YMCS.Marked.FiniteLevel.Flow
