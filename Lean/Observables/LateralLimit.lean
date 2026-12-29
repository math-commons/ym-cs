import LateralCorrection

/-!
# The full integer cube limit and the one-sided exponential bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

def diag (β : ℝ) (k : ℤ) (t : ℕ) := excessAt β k t t t

def Settles (β : ℝ) (k : ℤ) (r : ℕ) (M A : ℝ) :=
  0 ≤ A ∧ Tendsto (diag β k) atTop (𝓝 A) ∧ ∀ᶠ t in atTop, A ≤ diag β k t + toll r M t

theorem Ready.settles (h : Ready β k r n M) : ∃ A, Settles β k r M A := by
  obtain ⟨N,u⟩ := eventually_atTop.mp (h.decrease.and (eventually_ge_atTop 2))
  let Z (j : ℕ) := corrected β k r M (j+N)
  have a : Antitone Z := antitone_nat_of_succ_le fun j => by
    unfold Z
    rw [show j+1+N = j+N+1 by omega]
    exact (u _ (Nat.le_add_left ..)).1
  have b (j : ℕ) : 0 ≤ Z j := by
    have v := (u (j+N) (by omega)).2
    exact add_nonneg (excess_nonneg h.nn k v v v) (toll_nn ..)
  have c : BddBelow (Set.range Z) := ⟨0,by rintro _ ⟨j,rfl⟩;exact b j⟩
  have d : Tendsto (corrected β k r M) atTop (𝓝 (⨅ j, Z j)) :=
    (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf a c)
  refine ⟨_,le_ciInf b,?_,?_⟩
  · have y := d.sub (toll_zero h.rank h.rate)
    rw [sub_zero] at y
    exact y.congr fun t => add_sub_cancel_right _ _
  filter_upwards [eventually_ge_atTop N] with t f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f
  rw [add_comm N j]
  exact ciInf_le c j

lemma Ready.between (h : Ready β k r n M) (K : ℕ) :
    ∀ᶠ t in atTop, ∀ a ∈ Set.Icc t (K*t), ∀ b ∈ Set.Icc t (K*t), ∀ c ∈ Set.Icc t (K*t),
      excessAt β k a b c ∈ Set.Icc (diag β k (K*t) - K*toll r M t)
        (diag β k t + K*toll r M t) := by
  filter_upwards [h.reach_late K] with t w
  obtain ⟨J,g,e,q⟩ := w
  intro a ha b hb c hc
  have p := two_pos_nat g.floor
  have v {s : ℕ} (u : s ∈ Set.Icc t (K*t)) : (s:ℝ) - t ≤ (K:ℝ)*t :=
    (sub_le_self _ (by positivity)).trans (by exact_mod_cast u.2)
  have d (s : ℕ) : ((K*t:ℕ):ℝ)-s ≤ (K:ℝ)*t := by push_cast;exact sub_le_self _ (by positivity)
  have i := g.compare e le_rfl le_rfl le_rfl ha.1 hb.1 hc.1
    (ha.2.trans q) (hb.2.trans q) (hc.2.trans q) (v ha) (v hb) (v hc)
  have j := g.compare e ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 q q q (d a) (d b) (d c)
  unfold diag
  constructor <;> apply le_of_mul_le_mul_left _ p <;> linarith only [i,j]

#print axioms Ready.settles
#print axioms Ready.between

end YMCS.Five.Exterior.Counts
