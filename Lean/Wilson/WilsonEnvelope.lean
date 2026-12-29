import WilsonCloseness
/-!
# A bounded encoding that leaves every fixed interior rational unchanged eventually
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}


def pad (t : ℝ) := min t (1-t) / 3

lemma padding (e : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < pad t ∧ 2 * pad t < t ∧ t < 1-2*pad t := by
  obtain ⟨a,b⟩ := e
  unfold pad
  constructor
  · exact div_pos (lt_min a (by linarith)) (by norm_num)
  constructor <;> linarith only [a,b,min_le_left t (1-t),min_le_right t (1-t)]

lemma select_m (K : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ K / m < ε := by
  obtain ⟨n,c⟩ := exists_nat_gt (K / ε)
  refine ⟨n+1,by omega,?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))]
  push_cast
  linarith only [e,(div_lt_iff₀ e).mp c]

theorem Ready.equal_limit (p : Ready θ S v f) (a : Near S f x t) (b : Near S f y t)
    (h : t ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun i => v i (y i)-v i (x i)) f (𝓝 0) := by
  obtain ⟨d,l,r⟩ := padding h
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨m,g,u⟩ := select_m (modulus θ (pad t)) e
  filter_upwards [p.slab a b d l r m g (by rw [sub_self,abs_zero]; positivity)] with i z
  rw [dist_zero_right,Real.norm_eq_abs]
  exact z.trans_lt u

def save (S : I → ℕ) (v : I → ℤ → ℝ) (θ : ℝ) (i : I) (t : ℝ) :=
  let z := v i (slotAt S t i)
  if |z| ≤ |modulus θ (pad t)| then z else 0

lemma save_bound (S : I → ℕ) (v : I → ℤ → ℝ) (θ : ℝ) (i : I) (t : ℝ) :
    |save S v θ i t| ≤ |modulus θ (pad t)| := by
  unfold save
  dsimp only
  split
  · assumption
  simp

theorem Ready.saved (p : Ready θ S v f) (h : t ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ i in f, save S v θ i t = v i (slotAt S t i) := by
  obtain ⟨d,l,r⟩ := padding h
  filter_upwards [p.cool,(p.samples t).band (δ:=pad t) (by linarith) (by linarith)]
    with i e z
  have b := z.bounds e.period d
  have a := zero_le_one.trans (e.floor _ b.1.le b.2)
  exact if_pos ((abs_of_nonneg a).le.trans ((e.bounded d z).trans (le_abs_self _)))

#print axioms padding
#print axioms select_m
#print axioms Ready.equal_limit
#print axioms save_bound
#print axioms Ready.saved
end YMCS.Torus.WilsonLoop.Profile
