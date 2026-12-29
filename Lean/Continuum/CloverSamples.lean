import CloverPatch
import TorusMesh
/-! Realize positive-time points and their link reflections simultaneously. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

def doubleGrid (u : Mesh R) : Mesh R where
  a := u.a
  pos := u.pos
  sides i := ⟨(u.sides i).val + (u.sides i).val,by have := u.counts i; omega⟩
  counts i := by dsimp; have := u.counts i; omega
  ref := u.ref
  ref_count := u.ref_count
  nearest := u.nearest

lemma even_grid {L : Period} {δ : ℝ} (hR : 0 < R) (hL : L ∈ sizes) (hd : 0 < δ) :
    ∃ (b : Mesh R) (r : ℕ), (b.sides 2).val = r+1+r+1 ∧
      b.a < δ ∧ dist (lengths b) L < δ ∧ ∀ i, 1 < ((b.sides i).val : ℝ)*δ := by
  obtain ⟨u,ha,hx,hn⟩ := sampling hR
    (show (fun i => L i / 2) ∈ sizes from fun i => half_pos (hL i)) (half_pos hd)
  have sz (i : Axis) : ((doubleGrid u).sides i).val = (u.sides i).val + (u.sides i).val := rfl
  have va : (doubleGrid u).a = u.a := rfl
  have t := u.counts 2
  refine ⟨doubleGrid u,(u.sides 2).val-1,by rw [sz]; omega,
    ha.trans (half_lt_self hd),?_,?_⟩
  · rw [dist_pi_lt_iff hd]
    intro i
    have f := (dist_pi_lt_iff (half_pos hd)).mp hx i
    simp only [Real.dist_eq,lengths,sz,va,Nat.cast_add,abs_lt] at f ⊢
    constructor <;> linarith
  intro i
  simp only [sz,Nat.cast_add]
  linarith [hn i]

def turn (z : Axis → ℝ) (i : Axis) : ℝ := if i = 2 then 1-z i else z i

def lifted (x : Site N) (u : Axis → ℤ) (i : Axis) : ℝ :=
  ((x i).val:ℝ) / (N i).val + u i

lemma reflected_time (x : Site N) :
    ((reflectSite x 2).val : ℝ) / (N 2).val =
      1 - ((x 2).val : ℝ) / (N 2).val - 1 / (N 2).val := by
  have v := (x 2).val_lt
  have q : reflectSite x 2 = ↑((N 2).val - ((x 2).val+1) : ℕ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    simp [reflectSite,rev,Half.mirror]
    abel
  rw [q,ZMod.val_natCast_of_lt (by omega),Nat.cast_sub (by omega),
    Nat.cast_add,Nat.cast_one]
  have hp : (0:ℝ) < (N 2).val := by exact_mod_cast (N 2).property
  field_simp
  ring

lemma reflected_space (x : Site N) {i : Axis} (h : i ≠ 2) : reflectSite x i = x i := by
  simp only [reflectSite,rev,Half.mirror,h,if_false]
  abel

lemma approximate {δ : ℝ} (hd : 0 < δ) (e : (N 2).val = r+1+r+1)
    (hn : ∀ i, 1 < ((N i).val:ℝ) * δ) (z : Axis → ℝ)
    (hz : 4*δ < z 2 ∧ z 2 + 5*δ < 1/2) :
    ∃ (x : Site N) (u : Axis → ℤ), margin r 2 x ∧ dist (lifted x u) z < δ ∧
      dist (lifted (reflectSite x) u) (turn z) < 2*δ := by
  choose x hx using fun i => coordinate (z i) (N i) (hn i)
  have ht : ⌊z 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  have q := hx 2
  rw [ht,Int.cast_zero,add_zero,abs_lt] at q
  have hp : (0:ℝ) < (N 2).val := by exact_mod_cast (N 2).property
  have d := hn 2
  refine ⟨x,fun i => ⌊z i⌋,?_,?_,?_⟩
  · have a := (lt_div_iff₀ hp).mp (show 3*δ < ((x 2).val:ℝ)/(N 2).val by linarith)
    have b := (div_lt_iff₀ hp).mp (show ((x 2).val:ℝ)/(N 2).val < 1/2-4*δ by linarith)
    have en : ((N 2).val:ℝ) = r+1+r+1 := by exact_mod_cast e
    constructor
    · exact_mod_cast (show (2:ℝ) ≤ (x 2).val by linarith)
    exact_mod_cast (show ((x 2).val:ℝ)+2 < r by linarith)
  · rw [dist_pi_lt_iff hd]
    intro i
    rw [Real.dist_eq]
    exact hx i
  rw [dist_pi_lt_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  by_cases hi : i = 2
  · subst i
    have w := (div_lt_iff₀ hp).mpr (show 1 < δ * (N 2).val by linarith)
    have v : 0 < (1:ℝ) / (N 2).val := by positivity
    simp only [lifted,turn,if_true,ht,Int.cast_zero,add_zero,reflected_time,abs_lt]
    constructor <;> linarith
  simp only [lifted,turn,if_neg hi,reflected_space x hi]
  exact (hx i).trans (by linarith)

end LinkRP

end YMCS.Marked
end
