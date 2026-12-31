/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import HybridLogic

/-! Exhaustive checks on all frames with two worlds, and on all frames with three worlds for the
definitions of frame conditions. Validity is computed from the truth definition. -/

namespace HybridLogicTest.Exhaustive

open HybridLogic HybridLogic.Formula
open ModalLogic (Frame Valuation)

/-- The frame on `Fin n` whose accessibility is given by the bits of a number. -/
def frame (n code : ℕ) : Frame (Fin n) := ⟨fun w v => code.testBit (w.val * n + v.val) = true⟩

instance (n code : ℕ) : DecidableRel (frame n code).access :=
  fun w v => inferInstanceAs (Decidable (code.testBit (w.val * n + v.val) = true))

instance (n code : ℕ) : Decidable (Irreflexive (frame n code)) :=
  inferInstanceAs (Decidable (∀ w, ¬ (frame n code).access w w))
instance (n code : ℕ) : Decidable (Asymmetric (frame n code)) :=
  inferInstanceAs (Decidable (∀ w v, (frame n code).access w v → ¬ (frame n code).access v w))
instance (n code : ℕ) : Decidable (Antisymmetric (frame n code)) :=
  inferInstanceAs (Decidable
    (∀ w v, (frame n code).access w v → (frame n code).access v w → w = v))
instance (n code : ℕ) : Decidable (Intransitive (frame n code)) :=
  inferInstanceAs (Decidable
    (∀ w v u, (frame n code).access w v → (frame n code).access v u → ¬ (frame n code).access w u))
instance (n code : ℕ) : Decidable (Universal (frame n code)) :=
  inferInstanceAs (Decidable (∀ w v, (frame n code).access w v))
instance (n code : ℕ) : Decidable (Trichotomous (frame n code)) :=
  inferInstanceAs (Decidable
    (∀ w v, (frame n code).access w v ∨ w = v ∨ (frame n code).access v w))

/-- The nominal of the formulas with one nominal. -/
abbrev i : Formula Empty Unit := .nom ()

/-- The six definitions agree with the conditions on a frame. -/
def agree (n code : ℕ) : Bool :=
  decide (ValidOn (frame n code) (.imp i (neg (.diamond i)))) ==
      decide (Irreflexive (frame n code)) &&
  decide (ValidOn (frame n code) (.imp i (neg (.diamond (.diamond i))))) ==
      decide (Asymmetric (frame n code)) &&
  decide (ValidOn (frame n code) (.imp i (.box (.imp (.diamond i) i)))) ==
      decide (Antisymmetric (frame n code)) &&
  decide (ValidOn (frame n code) (.imp (.diamond (.diamond i)) (neg (.diamond i)))) ==
      decide (Intransitive (frame n code)) &&
  decide (ValidOn (frame n code) (.diamond i)) == decide (Universal (frame n code)) &&
  decide (ValidOn (frame n code) (.disj (.sat 1 (.diamond (.nom 0)))
      (.disj (.sat 1 (.nom 0)) (.sat 0 (.diamond (.nom 1)))) : Formula Empty (Fin 2))) ==
      decide (Trichotomous (frame n code))

example : ((List.range 16).all (agree 2)) = true := by decide +kernel

#guard (List.range 512).all (agree 3)

/-- Each condition holds on some and fails on some of the 16 frames with two worlds. -/
example : [(List.range 16).countP fun c => decide (Irreflexive (frame 2 c)),
    (List.range 16).countP fun c => decide (Asymmetric (frame 2 c)),
    (List.range 16).countP fun c => decide (Antisymmetric (frame 2 c)),
    (List.range 16).countP fun c => decide (Intransitive (frame 2 c)),
    (List.range 16).countP fun c => decide (Universal (frame 2 c)),
    (List.range 16).countP fun c => decide (Trichotomous (frame 2 c))] = [4, 3, 12, 4, 1, 12] := by
  decide +kernel

/-! ### The axioms -/

/-- Validity on all 16 frames with two worlds, for one atom and two nominals: every valuation, every
way to name worlds and every world. -/
def valid₂ (φ : Formula Unit (Fin 2)) : Bool :=
  (List.range 16).all fun c => decide (ValidOn (frame 2 c) φ)

/-- The atom. -/
abbrev p : Formula Unit (Fin 2) := .atom ()

/-- Formulas that involve an atom, both nominals and all operators. -/
def samples : List (Formula Unit (Fin 2)) :=
  [p, .nom 0, .nom 1, .falsum, .box p, .diamond (.nom 1), .sat 0 (.diamond p),
    .sat 1 (.box (.nom 0)), .imp (.nom 0) (.diamond (.conj p (.nom 1)))]

#guard samples.all fun φ =>
  valid₂ (.iff (.sat 0 φ) (neg (.sat 0 φ.neg))) && valid₂ (.iff (.sat 0 (.sat 1 φ)) (.sat 1 φ)) &&
  valid₂ (.imp (.nom 0) (.iff φ (.sat 0 φ))) && valid₂ (.imp (.diamond (.sat 0 φ)) (.sat 0 φ)) &&
  valid₂ (.imp (.sat 0 φ) (.box (.sat 0 φ))) && valid₂ (.iff (.diamond φ) (neg (.box φ.neg))) &&
  valid₂ (.imp (.conj (.diamond (.nom 0)) (.sat 0 φ)) (.diamond φ)) &&
  valid₂ (.imp (.sat 0 (.nom 1)) (.iff (.sat 0 φ) (.sat 1 φ)))

/-- The same search refutes similar formulas: converses, and laws with a side condition left out. -/
example : [valid₂ (.imp (.sat 0 p) (.diamond (.sat 0 p))), valid₂ (.imp p (.sat 0 p)),
    valid₂ (.iff p (.sat 0 p)), valid₂ (.imp (.diamond p) (.sat 0 p)),
    valid₂ (.iff (.sat 0 (.box p)) (.box (.sat 0 p))), valid₂ (.sat 0 (.nom 1)),
    valid₂ (.imp (.diamond (.nom 0)) (.diamond p))] =
    [false, false, false, false, false, false, false] := by decide +kernel

end HybridLogicTest.Exhaustive
