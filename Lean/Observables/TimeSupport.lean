import TimeSigned

/-!
# Passing discrete convex secants to supporting slopes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

def Ordered (f : ℝ → ℝ) :=
  ∀ u t v, 0 < u → u < t → t < v → slope f t u ≤ slope f t v

def Supports (f : ℝ → ℝ) (t z : ℝ) :=
  (∀ u, 0 < u → u < t → slope f t u ≤ z) ∧
  ∀ v, t < v → z ≤ slope f t v

lemma ordered_limit [l.NeBot] (a : Fine A l) (w : movingLimit A l B f)
    (e : ∀ᶠ i in l, Rising (B i)) : Ordered f := by
  intro u t v p s h
  have q := p.trans s
  have b := q.trans h
  have c := ticks_limit a.1 a.2 p
  have d := ticks_limit a.1 a.2 q
  have g := ticks_limit a.1 a.2 b
  have dc := Tendsto.sub d c
  have gd := Tendsto.sub g d
  rw [slope_comm f t u,slope_def_field,slope_def_field]
  apply le_of_tendsto_of_tendsto (((w _ q _ d).sub (w _ p _ c)).div dc (sub_ne_zero.mpr s.ne'))
    (((w _ b _ g).sub (w _ q _ d)).div gd (sub_ne_zero.mpr h.ne'))
  filter_upwards [ordered a.1 c d s,ordered a.1 d g h,many a.2 c p 2,e] with i m n y z
  exact (sandwich z y m (a.1 i)).2.trans (sandwich z (y.trans m.le) n (a.1 i)).1

lemma Ordered.support (w : Ordered f) (p : 0 < t) : ∃ z, Supports f t z := by
  let S := {z | ∃ u, 0 < u ∧ u < t ∧ z = slope f t u}
  have b (v) (h : t < v) : ∀ z ∈ S, z ≤ slope f t v := by
    rintro _ ⟨u,i,j,rfl⟩
    exact w u _ v i j h
  refine ⟨sSup S,fun u i j => le_csSup ⟨_,b _ (lt_add_one t)⟩ ⟨u,i,j,rfl⟩,
    fun v h => csSup_le ?_ (b v h)⟩
  exact ⟨_,t/2,by linarith,by linarith,rfl⟩

#print axioms ordered_limit
#print axioms Ordered.support

end YMCS.Marked.Stress.Time
