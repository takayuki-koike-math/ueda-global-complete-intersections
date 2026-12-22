import CLPTPower
import CLPTRootFrame
import ResiduePatchCover

/-! # Local frames for the principal parts of an extending power -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}

open KT3.IdealSequence KT3.SerreRestriction.StepTwo
open KT3.ResidueStalks.VolumeFrame (shrink)
namespace CLPT
variable {P : ProductCover i U n} {N : Edges U Torus} {u : J → X → ℂ} {d : ℕ}

theorem ratio_restrict {V' W' : Opens X} (a : Frame M V) (b : Frame M W)
    (l : V' ≤ V) (k : W' ≤ W) (hx : x ∈ V') (hy : x ∈ W') :
    ratio (shrink a l) (shrink b k) x = ratio a b x := by
  let T := V' ⊓ W'
  let z : T := ⟨x,hx,hy⟩
  exact (ratio_on _ _ inf_le_left inf_le_right z).trans
    (ratio_on a b (inf_le_left.trans l) (inf_le_right.trans k) z).symm

/-- A patch where the type system divided by the original generator
is represented by a holomorphic unit. -/
structure Window (P : ProductCover i U n) (u : J → X → ℂ) (j : J)
    {V : Opens X} (e : Frame M V) (p : Y) where
  W : Opens X
  left : W ≤ V
  right : W ≤ P.W j
  center : i.val.base p ∈ W
  a : X → ℂ
  good : ∀ x ∈ W, AX.Good a x
  unit : ∀ x ∈ W, a x ≠ 0
  formula : ∀ x ∈ W, u j x = P.w j x * a x

theorem window (hu : P.JetSystem N d u) (hj : p ∈ U j)
    (e : Frame M V) (hp : i.val.base p ∈ V) : Nonempty (Window P u j e p) := by
  obtain ⟨a,ha,ha₀,he⟩ := P.jet_unit hu hj
  have hn := ha.continuousAt.eventually_ne (ha₀.trans_ne one_ne_zero)
  have h := ((V ⊓ P.W j).isOpen.eventually_mem
    (show i.val.base p ∈ V ⊓ P.W j from ⟨hp,(P.trace j p).mpr hj⟩)).and (ha.near.and (hn.and he))
  obtain ⟨S,hs,ho,hp'⟩ := mem_nhds_iff.mp h
  exact ⟨⟨⟨S,ho⟩,fun _ hx => (hs hx).1.1,fun _ hx => (hs hx).1.2,hp',a,
    fun _ hx => (hs hx).2.1,fun _ hx => (hs hx).2.2.1,fun _ hx => (hs hx).2.2.2⟩⟩

namespace Window
variable {e : Frame M V} (D : Window P u j e p) (hI : Modules.FiniteLocallyFree (sheaf i))

def base := shrink e D.left
def ideal := shrink (P.frame j) D.right
def frame (d : ℕ) := PoleTensor.frame hI D.base D.ideal d

def sectionVal (d : ℕ) : sec (PoleTensor.twist M (sheaf i) d) D.W :=
  vec (D.frame hI d) le_rfl (AX.ofGood D.W (fun x => (D.a x)⁻¹ ^ d)
    (fun x hx => Jet.pow (Jet.inv (D.good x hx) (D.unit x hx)) d))

def read (d : ℕ) := Atlas.extend (A := AX) (W := D.W)
    (val (D.frame hI d) le_rfl (D.sectionVal hI d))

theorem read_eq (d : ℕ) (hx : x ∈ D.W) : D.read hI d x = (D.a x)⁻¹ ^ d := by
  unfold read sectionVal
  rw [val_vec]
  exact Atlas.extend_eq _ ⟨x,hx⟩

theorem nonzero (d : ℕ) : D.read hI d (i.val.base p) ≠ 0 := by
  rw [D.read_eq hI d D.center]
  exact pow_ne_zero _ (inv_ne_zero (D.unit _ D.center))

end Window

end CLPT
end
end KT3.CI
#print axioms KT3.CI.CLPT.ratio_restrict
#print axioms KT3.CI.CLPT.window
#print axioms KT3.CI.CLPT.Window.read_eq
#print axioms KT3.CI.CLPT.Window.nonzero
