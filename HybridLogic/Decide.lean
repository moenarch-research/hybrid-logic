/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import HybridLogic.Formula
public import Mathlib.Data.Fintype.Pi

/-!
# Deciding truth and validity in finite frames

Truth at a world of a finite model is decidable. If the types of atoms and nominals are finite as
well, validity on a frame is decidable, by running through all valuations and all ways to name
worlds. This is meant for testing small frames.
-/

@[expose] public section

universe u v w

namespace HybridLogic

open ModalLogic (Frame Valuation)

variable {World : Type u} {Atom : Type v} {Nom : Type w}

/-- Truth at a world of a finite model is decidable. -/
instance decidableHolds [Fintype World] [DecidableEq World] (M : Model World Atom Nom)
    [DecidableRel M.frame.access] [∀ w a, Decidable (M.val w a)] :
    ∀ (w : World) (φ : Formula Atom Nom), Decidable (Holds M w φ)
  | w, .atom a => inferInstanceAs (Decidable (M.val w a))
  | w, .nom i => inferInstanceAs (Decidable (w = M.nom i))
  | _, .falsum => inferInstanceAs (Decidable False)
  | w, .imp φ ψ =>
    have := decidableHolds M w φ
    have := decidableHolds M w ψ
    inferInstanceAs (Decidable (Holds M w φ → Holds M w ψ))
  | w, .box φ =>
    have := fun v => decidableHolds M v φ
    inferInstanceAs (Decidable (∀ v, M.frame.access w v → Holds M v φ))
  | w, .diamond φ =>
    have := fun v => decidableHolds M v φ
    inferInstanceAs (Decidable (∃ v, M.frame.access w v ∧ Holds M v φ))
  | _, .sat i φ => decidableHolds M (M.nom i) φ

/-- For validity it is enough to consider valuations with values in `Bool`. -/
theorem validOn_iff_forall_bool {F : Frame World} {φ : Formula Atom Nom} :
    ValidOn F φ ↔ ∀ (V : World → Atom → Bool) (g : Nom → World) (w : World),
      Holds ⟨F, fun w a => V w a = true, g⟩ w φ := by
  classical
  refine ⟨fun h V g w => h _ g w, fun h V g w => ?_⟩
  simpa using h (fun w a => decide (V w a)) g w

/-- Validity on a finite frame, for finitely many atoms and nominals, is decidable. -/
instance decidableValidOn [Fintype World] [DecidableEq World] [Fintype Atom] [DecidableEq Atom]
    [Fintype Nom] [DecidableEq Nom] (F : Frame World) [DecidableRel F.access]
    (φ : Formula Atom Nom) : Decidable (ValidOn F φ) :=
  have (V : World → Atom → Bool) (g : Nom → World) (w : World) :
      Decidable (Holds ⟨F, fun w a => V w a = true, g⟩ w φ) :=
    have : DecidableRel (Model.mk F (fun w a => V w a = true) g).frame.access :=
      inferInstanceAs (DecidableRel F.access)
    have (w : World) (a : Atom) :
        Decidable ((Model.mk F (fun w a => V w a = true) g).val w a) :=
      inferInstanceAs (Decidable (V w a = true))
    decidableHolds _ w φ
  decidable_of_iff _ validOn_iff_forall_bool.symm

end HybridLogic
