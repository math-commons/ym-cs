import SingleSignedRank

/-!
# The three-trace score and a single marked channel along one unscheduled sequence
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u : ℝ} {w : ℕ → ℝ}

open InfiniteBox
variable {J : Bool}

def Found (l r : ℕ) (J : Bool) (B : ℝ) :=
  ∃ n : ℕ, B ≤ n ∧ ∃ᶠ w in BoxControl.fine,
    raw3 1 l B (short n w) ≤ r + (1/2:ℝ) ∧
    exp (-(1/B))^n < Elementary.rawSignal l (3*n) J w

def Active (l r : ℕ) := ∃ J, ∃ᶠ B in atTop, Found l r J B

lemma found_scalar (o : 0 < r) (h : Active l r) : ThermalBound.Scalar l r := by
  obtain ⟨J,t⟩ := h
  obtain ⟨B,⟨n,v,b⟩,u,j⟩ := (t.and_eventually ((three_exact o).and (eventually_gt_atTop 0))).exists
  have p : 0 < n := by exact_mod_cast j.trans_le v
  refine (u l 1 one_pos).mp ⟨n,by exact_mod_cast p,(r:ℝ)+1/2,by linarith,?_⟩
  exact (short_limit p).frequently (b.mono fun _ d => d.1)

lemma found_signal (h : ∃ᶠ B in atTop, Found l r J B) : Elementary.Repeated l J := by
  intro ρ i
  refine frequently_atTop.2 fun m => ?_
  obtain ⟨B,⟨n,v,b⟩,u,t,j⟩ := (h.and_eventually ((eventually_ge_atTop (m:ℝ)).and
    ((eventually_ge_atTop (1/ρ)).and (eventually_gt_atTop 0)))).exists
  have d : 1/B ≤ ρ := by
    rw [div_le_iff₀ j,mul_comm]
    exact (div_le_iff₀ i).mp t
  exact ⟨n,by exact_mod_cast u.trans v,b.mono fun _ p =>
    lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg d)) n) p.2⟩

theorem collision (s : ThermalBound.Scalar l r) (h : Elementary.Repeated l J) (i : 0 < C) :
    Found l r J C := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have w := (AlongTime.Window.standard_iff a).mpr s
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have b := t.eventually (score3_late a one_pos one_pos w
    (by linarith : (r:ℝ)<r+1/2) C)
  obtain ⟨n,d,v,p,g⟩ := ((h (1/C) (by positivity)).and_eventually (b.and
    ((eventually_gt_atTop 0).and (t.eventually (eventually_ge_atTop C))))).exists
  exact ⟨n,g,(d.and_eventually ((short_limit p).eventually v)).mono fun _ f =>
    ⟨le_of_lt f.2,f.1⟩⟩

theorem active_iff (o : 0 < r) (l : ℕ) :
    Active l r ↔ ThermalBound.Scalar l r ∧ Survives l := by
  constructor
  · intro h
    have b := found_scalar o h
    obtain ⟨J,t⟩ := h
    exact ⟨b,(Elementary.sequence_iff b).mpr ⟨J,found_signal t⟩⟩
  rintro ⟨s,h⟩
  obtain ⟨J,t⟩ := (Elementary.sequence_iff s).mp h
  exact ⟨J,((eventually_gt_atTop 0).mono fun _ i => collision s t i).frequently⟩

#print axioms found_scalar
#print axioms found_signal
#print axioms collision
#print axioms active_iff

end YMCS.Five.Exterior.OneSquare
