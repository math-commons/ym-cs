import WilsonRidgeScale
/-!
# Variable time arguments as fractions of the fine lattice period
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


structure Ready (θ : ℝ) (S : I → ℕ) (v : I → ℤ → ℝ) (f : Filter I) : Prop where
  grows : Tendsto S f atTop
  cool : ∀ᶠ i in f, Cool (S i) θ (v i)

def Near (S : I → ℕ) (f : Filter I) (x : I → ℤ) (t : ℝ) :=
  Tendsto (fun i => (x i:ℝ) / S i) f (𝓝 t)

def slotAt (S : I → ℕ) (t : ℝ) : I → ℤ := fun i => ⌊t * S i⌋

lemma Ready.pull (a : Ready θ S v f) (q : Tendsto φ g f) :
    Ready θ (S ∘ φ) (v ∘ φ) g := ⟨a.grows.comp q,q.eventually a.cool⟩

lemma Near.pull (a : Near S f x t) (q : Tendsto φ g f) :
    Near (S ∘ φ) g (x ∘ φ) t := Tendsto.comp a q

lemma Ready.round (a : Ready θ S v f) {r : I → ℝ} (q : Tendsto r f (𝓝 t)) :
    Near S f (fun i => slotAt S (r i) i) t := by
  have y := q.sub (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp a.grows))
  rw [sub_zero] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' y q ?_ ?_
  · filter_upwards [a.cool] with i b
    have e := b.period
    have z : 0 < (S i:ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [le_div_iff₀ z,sub_mul,inv_mul_cancel₀ z.ne']
    unfold slotAt
    linarith only [Int.lt_floor_add_one (r i * S i)]
  filter_upwards [a.cool] with i b
  have e := b.period
  exact (div_le_iff₀ (by positivity : 0 < (S i:ℝ))).mpr (Int.floor_le _)

lemma Ready.samples (a : Ready θ S v f) (t : ℝ) : Near S f (slotAt S t) t :=
  a.round tendsto_const_nhds

lemma Near.band (u : Near S f x t) (l : δ < t) (r : t < 1-δ) :
    ∀ᶠ i in f, inter (S i) δ (x i) :=
  (Tendsto.eventually u (le_mem_nhds l)).and (Tendsto.eventually u (ge_mem_nhds r))

#print axioms Ready
#print axioms Ready.pull
#print axioms Near.pull
#print axioms Ready.round
#print axioms Ready.samples
#print axioms Near.band
end YMCS.Torus.WilsonLoop.Profile
