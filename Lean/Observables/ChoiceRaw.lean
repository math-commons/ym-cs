import ChoiceSum

/-!
# A single signed lattice estimate for finitely many words of different degrees
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

def siteAt (N : Shape) (w : Mesh 1) (x : StateWord) := lattice N (round x.data) w

def wordAt (N : Shape) (w : Mesh 1) (l : ℕ) (x : StateWord) :=
  Torus.moment w.a (beta 1 w.a) l w.ref x.data.labels (siteAt N w x)

def pairAt (N : Shape) (w : Mesh 1) (l : ℕ) (x y : StateWord) :=
  innerRP (beta 1 w.a) l (entry w l x.data (siteAt N w x)) (entry w l y.data (siteAt N w y))

def sumAt (c : Fin m → ℂ) (R : Fin m → StateWord) (f : StateWord → ℂ) := ∑ i, c i * f (R i)

def testAt (c : Fin m → ℂ) (R : Fin m → StateWord) (f : StateWord → StateWord → ℂ) :=
  (FourStrip.contract c c (fun i j => f (R i) (R j))).re

lemma pack_entry (N : Shape) (w : Mesh 1) (l : ℕ) (x : StateWord) :
    pack w l x.data.labels (siteAt N w x) {base} = entry w l x.data (siteAt N w x) := by
  funext U
  have h (j) : Board.site (siteAt N w x j) base = siteAt N w x j := by ext; simp [Board.site,base]
  simp only [pack,entry,prod_singleton,h]

set_option maxHeartbeats 800000 in
theorem lattice_bound (w : Mesh 1) (l : ℕ)
    (h : ∀ i j, LengthChange.Match (siteAt (rect a b r r) w (R i) j) (siteAt (rect a b r s) w (R i) j))
    (g : ∀ i j, margin r 2 (siteAt (rect a b r r) w (R i) j)) (c : Fin m → ℂ) :
    ‖sumAt c R (wordAt (rect a b r s) w l) - sumAt c R (wordAt (rect a b r r) w l)‖^2 ≤
      testAt c R (pairAt (rect a b r r) w l) * LengthChange.price (beta 1 w.a) l a b r s := by
  let Q := fun i => piece w l (R i).data.labels (siteAt (rect a b r r) w (R i)) {base}
  let G := fun i => pack w l (R i).data.labels (siteAt (rect a b r r) w (R i)) {base}
  have v (i) : Continuous (Q i) := (cont ..).comp fill_cont
  have u (i) := early_pack (count a b r r) (g i) base_front w l (R i).data.labels
  have p := LengthChange.change_bound (held w) l a b r s (FourStrip.total c Q)
    (continuous_finsetSum _ fun i _ => continuous_const.mul (v i))
  erw [change_sum v l s c,change_sum v l r c,change_square (G:=G) (Q:=Q) l (fun i => (u i).1) (fun i => (u i).2)] at p
  unfold Q G at p
  have z i j : LengthChange.Match (siteAt (rect a b r r) w (R i) j) (siteAt (rect a b r r) w (R i) j) :=
    ⟨rfl,rfl,rfl⟩
  simp_rw [fun i => same_base (h i) (g i) w l (R i).data.labels,
    fun i => same_base (z i) (g i) w l (R i).data.labels,base_eq,pack_entry] at p
  exact p

#print axioms pack_entry
#print axioms lattice_bound

end YMCS.Marked.InfiniteBox.Choice
