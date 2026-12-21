import ProductFlatLift
import NormalPicardAlong
import PoleTensor

/-! # The actual sheaf of sections with bounded pole order on the union -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open KT3.FlatExtension
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n) (cov : iSup U = ⊤)
    (L : HolBundle.Object A 1)

open AnalyticGeometry.Cartier.Pullback Descent Descent.Frame

abbrev inclusion : (FlatPicard.atlas AX P.W).object ⟶ AX.object :=
  Atlas.morphism (AX.open_embedding (iSup P.W)).immersion.regular

abbrev idealOnUnion := (Modules.inverse (ringed P.inclusion)).obj (IdealSequence.sheaf i)

def gen (j : J) : Descent.Frame P.idealOnUnion (patches P.W j) :=
  LinePull.along (ringed P.inclusion) (P.frame j) le_rfl

theorem idealFinite : Modules.FiniteLocallyFree P.idealOnUnion := by
  let b : RankDescent.Frames P.idealOnUnion 1 :=
    ⟨J,patches P.W,covers P.W,fun j => LinePull.one (P.gen j)⟩
  exact b.rank.finite

variable {P cov L}
namespace UnitLift
variable (D : P.UnitLift cov L)

abbrev twisted (ν : ℕ) := PoleTensor.twist D.lift.line.sheaf P.idealOnUnion ν

abbrev Sections (ν : ℕ) := ∀ j, sec (D.twisted ν) (patches P.W j)

def poleFrame (ν : ℕ) (j : J) : Descent.Frame (D.twisted ν) (patches P.W j) :=
  PoleTensor.frame P.idealFinite (D.basis.frame j) (P.gen j) ν

def numerator (ν : ℕ) (j : J) : sec (D.twisted ν) (patches P.W j) ≃ AX.Ring (P.W j) :=
  (Framing.coord (D.poleFrame ν j) le_rfl).toEquiv.trans (OpenCoefficient.equiv AX (le_iSup P.W j))

theorem change (ν : ℕ) (j k : J) {T : Opens (Domain P.W)}
    (h : T ≤ patches P.W j) (g : T ≤ patches P.W k) :
    coeff (D.poleFrame ν j) (D.poleFrame ν k) h g =
      (coeff (D.basis.frame j) (D.basis.frame k) h g : R (FlatPicard.atlas AX P.W).object.space.toRingedSpace T) *
        coeff (P.gen k) (P.gen j) g h ^ ν :=
  PoleTensor.coeff_frame P.idealFinite (D.basis.frame j) (P.gen j) ν
    (D.basis.frame k) (P.gen k) h g

end UnitLift

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.idealFinite
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.numerator
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.UnitLift.change
