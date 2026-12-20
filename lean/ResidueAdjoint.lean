import PoleFrame
import ResidueAtlasIso

/-! # The adjoint of the residue is an isomorphism

Pull back the ambient frames and identify them with the frames along the
divisor. The equality on the generating inverse-image opens extends to all
smaller opens by restriction. Gluing these local isomorphisms recovers
the actual adjoint of the residue by the uniqueness of the residue formula.
-/

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame RankDescent
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5800
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 160000

namespace KT3.ResidueStalks.ScalarRestriction.Matching
noncomputable section
variable {X Y : RingedSpace.{0}} {f : Y ⟶ X} {M : Modules.Mod X} {N : Modules.Mod Y}
  (D : Matching f M N) {T : Opens Y}

def system : RankDescent.Frames M 1 where
  I := D.I
  U := D.U
  cover := D.cover
  e j := PoleFrame.one (D.simple j)

def pulled (j : D.I) : Frame ((Modules.inverse f).obj M) (pre f (D.U j)) :=
  (FramePullback.frames f D.system).line.frame j

theorem pulled_change (j k : D.I) (h : T ≤ pre f (D.U j)) (l : T ≤ pre f (D.U k)) :
    coeff (D.pulled j) (D.pulled k) h l = coeff (D.along j) (D.along k) h l := by
  have e : coeff (D.pulled j) (D.pulled k) (mono f (T := D.U j ⊓ D.U k) inf_le_left)
      (mono f inf_le_right) =
      scalar f (D.U j ⊓ D.U k) (coeff (D.simple j) (D.simple k) inf_le_left inf_le_right) :=
    FramePullback.line f D.system j k (T := D.U j ⊓ D.U k) inf_le_left inf_le_right
  have hl : T ≤ pre f (D.U j ⊓ D.U k) := fun _ hx ↦ ⟨h hx,l hx⟩
  have he := congrArg (resR hl) (e.trans (D.transition j k))
  rwa [coeff_res,coeff_res] at he

def identify (j : D.I) (h : T ≤ pre f (D.U j)) :
    sec ((Modules.inverse f).obj M) T ≃ₗ[R Y T] sec N T :=
  (Framing.coord (D.pulled j) h).trans (Framing.coord (D.along j) h).symm

def localIdentification :
    LocalMap ((Modules.inverse f).obj M) N (fun j ↦ pre f (D.U j)) where
  map j _ h := (D.identify j h).toLinearMap
  natural := by
    intro j V W h k z
    change resM k (vec (D.along j) h (val (D.pulled j) h z)) =
      vec (D.along j) _ (val (D.pulled j) _ (resM k z))
    rw [← vec_res,val_res]
  agree := by
    intro j k V h l z
    apply (Framing.coord (D.along j) h).injective
    change val (D.along j) h (vec (D.along j) h (val (D.pulled j) h z)) =
      val (D.along j) h (vec (D.along k) l (val (D.pulled k) l z))
    rw [val_vec,Framing.val_change (D.along j) (D.along k) h l,val_vec,
      Framing.val_change (D.pulled j) (D.pulled k) h l,D.pulled_change]

theorem cover_pre : (⨆ j, pre f (D.U j)) = ⊤ :=
  (FramePullback.frames f D.system).cover

/-- The isomorphism obtained by identifying the two systems of frames locally. -/
def adjunctionIso : (Modules.inverse f).obj M ≅ N :=
  D.localIdentification.iso D.cover_pre (fun j _ h ↦ (D.identify j h).bijective)

theorem identify_local (j : D.I) (h : T ≤ pre f (D.U j)) (z : sec ((Modules.inverse f).obj M) T) :
    D.adjunctionIso.hom.val.app (op T) z =
      vec (D.along j) h (val (D.pulled j) h z) := by
  have he := D.localIdentification.formula D.cover_pre z j le_rfl h
  rw [Framing.resM_id,Framing.resM_id] at he
  exact he

theorem adjunctionIso_residue :
    (Modules.proposition_3_99_ii f).unit.app M ≫ (Modules.direct f).map D.adjunctionIso.hom =
      D.residue := by
  apply D.residue_unique
  intro j V h a
  change val (D.along j) (mono f h)
    (D.adjunctionIso.hom.val.app (op (pre f V)) (PullbackStalk.pullSection f M V a)) = _
  rw [D.identify_local j (mono f h),val_vec]
  exact FramePullback.triv_coord f (PoleFrame.one (D.simple j)) h a 0

theorem adjoint_eq : D.adjoint = D.adjunctionIso.hom := by
  apply (Modules.homEquiv f M N).injective
  exact D.via_unit.trans D.adjunctionIso_residue.symm

theorem adjoint_isIso : IsIso D.adjoint := by
  rw [D.adjoint_eq]
  infer_instance

end
end KT3.ResidueStalks.ScalarRestriction.Matching

#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.adjunctionIso
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.adjunctionIso_residue
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.adjoint_isIso