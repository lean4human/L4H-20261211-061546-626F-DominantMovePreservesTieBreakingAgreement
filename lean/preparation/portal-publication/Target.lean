import Mathlib

def wishpool_target_prop : Prop :=
  let outcome (subtractions : List Nat) (friendly : Bool) (heap : Nat) : Nat × Nat :=
    let history : Array (Nat × Nat) := Nat.rec (Array.empty : Array (Nat × Nat))
      (fun currentHeap outcomes =>
        let best := subtractions.foldl (fun (best : Nat × Nat) step =>
          if 0 < step ∧ step ≤ currentHeap then
            let continuation := (outcomes[currentHeap - step]?).getD (0, 0)
            let own := step + continuation.2
            if best.1 < own then
              (own, continuation.1)
            else if best.1 = own then
              (own, if friendly then max best.2 continuation.1 else min best.2 continuation.1)
            else
              best
          else
            best) (0, 0)
        outcomes.push best)
      (heap + 1)
    (history[heap]?).getD (0, 0)
  ∀ s₁ s₂ s₃ : Nat, 0 < s₃ → s₃ < s₂ → s₂ < s₁ → 2 * s₂ ≤ s₁ →
    (∀ h : Nat, outcome [s₃, s₂] true h = outcome [s₃, s₂] false h) →
    ∀ h : Nat, outcome [s₃, s₂, s₁] true h = outcome [s₃, s₂, s₁] false h
