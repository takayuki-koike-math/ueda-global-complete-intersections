import LinearFrameLift
import LinearFrameANNS
import LinearFrameExact

/-! # An intrinsic unitary structure gives parallel ambient frames about Y -/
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


open FlatIdeal KodairaEmbedding.AlongOpen

theorem FlatOn.flatNear {V : Opens X} (hM : Modules.Invertible M)
    (h : FlatOn M V) (hv : ∀ p, i.val.base p ∈ V) : FlatNear i M := by
  obtain ⟨u⟩ := h
  let B := AX.openAtlas V
  let b := u.frames.line
  have hb := FlatLine.unitary_of_structure u
  let l := incl AX V
  choose G f j k he using fun p => LiftOpen.adapt (V := V) hM b ⟨i.val.base p,hv p⟩
  refine ⟨G,f,fun p => (he p).1,?_⟩
  intro p q x hp hq
  let y : V := ⟨x,(he p).2.1 hp⟩
  let O := fun p => pre (Y := TopCat.of V) (A := B) l (G p)
  let T := O p ⊓ O q
  let z : T := ⟨y,hp,hq⟩
  have hc := LinePull.restricted_coeff (Y := TopCat.of V) (AX := AX) (A := B) (O := O)
    l f (fun _ _ => Iff.rfl) p q T inf_le_left inf_le_right z
  refine (congrArg norm hc.symm).trans ?_
  have hw := matched (b.frame (j p)) (b.frame (j q))
    (along (Y := TopCat.of V) (A := B) l (f p)) (along (Y := TopCat.of V) (A := B) l (f q))
    (k p) (k q) (he p).2.2 (he q).2.2 (S := T) inf_le_left inf_le_right
  exact (congrArg (fun s => ‖B.object.value z s‖) hw).trans
    (FlatIdeal.unit (Y := TopCat.of V) (A := B) b hb
      (j p) (j q) (inf_le_left.trans (k p)) (inf_le_right.trans (k q)) z)

theorem flatNear_iff (i : A.object ⟶ AX.object) (hM : Modules.Invertible M) :
    FlatNear i M ↔ ∃ V : Opens X, (∀ y, i.val.base y ∈ V) ∧ FlatOn M V :=
  ⟨fun h => h.restrict hM,fun ⟨_,hv,h⟩ => h.flatNear hM hv⟩

theorem Cover.exact_of_restriction [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    (P : Cover D n U) (hi : ClosedEmbedding.Presentation i)
    (h : ∃ V : Opens X, (∀ y, i.val.base y ∈ V) ∧ FlatOn D.M V) :
    ∃ u, P.FixedFrame u ∧ ∀ j k p, p ∈ U j → p ∈ U k → ∀ᶠ x in 𝓝 (i.val.base p),
      u j x = transition P.N j k p • u k x :=
  P.exact_of_flat hi ((flatNear_iff i D.inv).mpr h)

open AnalyticGeometry.Potentials.FlatLines AnalyticGeometry.Cartier.Pullback

theorem flat_pull_iff {N : Modules.Mod AX.object.space.toRingedSpace}
    (i : A.object ⟶ AX.object) (hM : Modules.Invertible M) (hN : Modules.Invertible N)
    (e : lineClass M hM = lineClass N hN) :
    SpaceBundle.Flat.definition_2_123 A.object (pull i M) 1 ↔
      SpaceBundle.Flat.definition_2_123 A.object (pull i N) 1 := by
  rw [← sheaf_image_iff (R := A.object) (FramePullback.invertible (ringed i) hM),
    ← sheaf_image_iff (R := A.object) (FramePullback.invertible (ringed i) hN)]
  rw [← Intersection.restrict_apply i hM,← Intersection.restrict_apply i hN,e]

theorem FlatOn.congr {N : Modules.Mod AX.object.space.toRingedSpace} {V : Opens X}
    (hM : Modules.Invertible M) (hN : Modules.Invertible N) (e : lineClass M hM = lineClass N hN) :
    FlatOn M V ↔ FlatOn N V :=
  flat_pull_iff (Y := TopCat.of V) (A := AX.openAtlas V) (incl AX V) hM hN e

theorem FlatNear.congr {N : Modules.Mod AX.object.space.toRingedSpace}
    (i : A.object ⟶ AX.object) (hM : Modules.Invertible M) (hN : Modules.Invertible N)
    (e : lineClass M hM = lineClass N hN) :
    FlatNear i M ↔ FlatNear i N := by
  rw [flatNear_iff i hM,flatNear_iff i hN]
  exact exists_congr fun _ => and_congr_right fun _ => FlatOn.congr hM hN e

/-- Transport the neighborhood statement, in particular from the divisor
line on a slice to the restriction of the original line. -/
theorem FlatNear.iso {N : Modules.Mod AX.object.space.toRingedSpace}
    (i : A.object ⟶ AX.object) (hM : Modules.Invertible M) (hN : Modules.Invertible N)
    (e : Nonempty (M ≅ N)) : FlatNear i M ↔ FlatNear i N :=
  FlatNear.congr i hM hN ((class_eq_iff hM hN).mpr e)

end
end KT3.CI
#print axioms KT3.CI.FlatOn.flatNear
#print axioms KT3.CI.flatNear_iff
#print axioms KT3.CI.Cover.exact_of_restriction
#print axioms KT3.CI.flat_pull_iff
#print axioms KT3.CI.FlatOn.congr
#print axioms KT3.CI.FlatNear.congr
#print axioms KT3.CI.FlatNear.iso
