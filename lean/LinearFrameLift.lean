import LinearFrameNear
import ANNS.ChapterIII.KazamaOpenSections
import ANNS.ChapterIII.KodairaOpenJet

/-! # Lifting a frame back through the open inclusion -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {a b c p : Y} {x : X}
    {M : Modules.Mod AX.object.space.toRingedSpace}


open Opposite FlatIdeal KodairaEmbedding.AlongOpen

namespace LiftOpen
variable {V W T : Opens X}

local notation "ιV" => incl AX V
local notation "B" => AX.openAtlas V
local notation "onV" => pre (Y := TopCat.of V) (A := B) ιV
local notation "resV" => pull (Y := TopCat.of V) (A := B) ιV
local notation "frameV" => along (Y := TopCat.of V) (A := B) ιV

theorem lift_unit (h : W ≤ V) (s : (R (AX.openAtlas V).object.space.toRingedSpace (onV W))ˣ) :
    ∃ u : (R AX.object.space.toRingedSpace W)ˣ, (incl AX V).val.c.app (op W) u.val = s.val := by
  let e := Kazama.OpenModel.identify AX V W h
  let u := Units.map e.symm.toMonoidHom s
  refine ⟨u,?_⟩
  have hh : e u.val = s.val := e.apply_symm_apply s.val
  refine Eq.trans ?_ hh
  apply Subtype.ext
  funext x
  let y : W := ⟨x.val.val,x.property⟩
  exact (Atlas.value (A := B) (W := onV W) ((incl AX V).val.c.app (op W) u.val) x).symm.trans
    ((LocRingSpC.remark_3_95 ιV (V := W) x u.val).trans
      ((Atlas.value (A := AX) (W := W) u.val y).trans
        (Kazama.OpenModel.lower_val AX V W u.val x).symm))

theorem adapt (hM : Modules.Invertible M) (b : Framing (resV M)) (x : V) :
    ∃ (G : Opens X) (g : Frame M G) (j : b.I) (k : onV G ≤ b.family j),
      x.val ∈ G ∧ G ≤ V ∧ coeff (frameV g) (b.frame j) le_rfl k = 1 := by
  let d := (RankDescent.Frames.ofRank hM).line
  obtain ⟨a,ha⟩ := FlatLine.covers (X := AX.object) d x.val
  obtain ⟨j,hj⟩ := FlatLine.covers (X := (AX.openAtlas V).object) b x
  let H : Opens X :=
    ⟨Subtype.val '' ((show Opens V from b.family j) : Set V),V.isOpen.isOpenMap_subtypeVal _ (b.family j).isOpen⟩
  let G := d.family a ⊓ H
  have m : G ≤ d.family a := inf_le_left
  have hv : G ≤ V := by
    rintro _ ⟨_,y,_,rfl⟩
    exact y.property
  have k : onV G ≤ b.family j := by
    rintro y ⟨_,z,hz,he⟩
    exact (show z = y from Subtype.ext he) ▸ hz
  have hx : x.val ∈ G := ⟨ha,x,hj,rfl⟩
  let t := Descent.Frame.trans (frameV (d.frame a)) (b.frame j)
    (mono (Y := TopCat.of V) (A := B) ιV m) k
  obtain ⟨u,hu⟩ := lift_unit (AX := AX) hv t
  obtain ⟨g,hg⟩ := prescribed (d.frame a) m u
  refine ⟨G,g,j,k,hx,hv,?_⟩
  apply same (frameV (d.frame a)) (b.frame j) (frameV g)
    (mono (Y := TopCat.of V) (A := B) ιV m) k
  exact (along_coeff (Y := TopCat.of V) (A := B) (i := ιV) (d.frame a) g m).trans
    ((congrArg ((incl AX V).val.c.app (op G)) hg).trans hu)

end LiftOpen

end
end KT3.CI
#print axioms KT3.CI.LiftOpen.lift_unit
#print axioms KT3.CI.LiftOpen.adapt
