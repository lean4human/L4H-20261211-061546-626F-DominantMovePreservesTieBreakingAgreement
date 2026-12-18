import Target

abbrev DPay := ℕ × ℕ

def dTab (subtractions : List Nat) (friendly : Bool) (n : Nat) : Array (Nat × Nat) :=
  Nat.rec (Array.empty : Array (Nat × Nat))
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
      n

def dV (l : List Nat) (f : Bool) (n : ℕ) := ((dTab l f (n+1))[n]?).getD (0,0)

lemma dLookup (l : List Nat) (f : Bool) (n : ℕ) :
    (dTab l f n).size = n ∧
    ∀ i < n, ((dTab l f n)[i]?).getD (0,0) = dV l f i := by
  induction n with
  | zero => exact ⟨rfl,fun i hi => by omega⟩
  | succ n ih =>
    constructor
    · simp only [dTab,Array.size_push] at *
      exact congrArg Nat.succ ih.1
    intro i hi
    by_cases eq : i = n
    · subst i; rfl
    have lt : i < (dTab l f n).size := by rw [ih.1]; omega
    refine Eq.trans ?_ (ih.2 i (by omega))
    have sz := ih.1
    unfold dTab at sz ⊢
    simp only [Array.getElem?_push,sz,eq,Ne.symm eq,↓reduceIte]


def dM (d : ℕ) (p : DPay) : DPay := (d+p.2,p.1)
def dP (f : Bool) (p q : DPay) :=
  if p.1 < q.1 then q else if p.1 = q.1 then
    (q.1,if f then max p.2 q.2 else min p.2 q.2) else p
def dR (f : Bool) (p q : DPay) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ if f then p.2 ≤ q.2 else q.2 ≤ p.2)

lemma dCmp (f : Bool) (p q : DPay) :
    (dP f p q = p ∨ dP f p q = q) ∧ dR f p (dP f p q) ∧ dR f q (dP f p q) ∧
    (dR f p q → dP f p q = q) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  cases f <;> simp [dP,dR] <;> split_ifs <;> simp <;> omega

def dStep (l : List ℕ) (f : Bool) (n : ℕ) (p : DPay) (d : ℕ) :=
  if 0 < d ∧ d ≤ n then dP f p (dM d (dV l f (n-d))) else p

lemma dRec (l : List ℕ) (f : Bool) (n : ℕ) :
    dV l f n = l.foldl (dStep l f n) (0,0) := by
  have h := dLookup l f n
  have sz := h.1
  have get := h.2
  unfold dV
  unfold dTab at sz get ⊢
  simp only [Array.getElem?_push,sz,↓reduceIte,Option.getD_some]
  congr 1
  funext p d
  by_cases hd : 0 < d ∧ d ≤ n
  · simp only [dStep,hd,↓reduceIte,get (n-d) (by omega)]
    rfl
  simp only [dStep,hd,↓reduceIte]

def dC (l : List ℕ) (f : Bool) (n d : ℕ) :=
  if d ≤ n then dM d (dV l f (n-d)) else (0,0)

variable {a b c : ℕ}



lemma dExpand (l : List ℕ) (f : Bool) (n : ℕ) (p : DPay) {d : ℕ} (hd : 0 < d)
    (hp : p.1 = 0 → p.2 = 0) :
    dStep l f n p d = dP f p (dC l f n d) := by
  by_cases e : d ≤ n
  · simp [dStep,dC,e,hd]
  simp only [dStep,dC,e,and_false,↓reduceIte,dP]
  obtain ⟨x,y⟩ := p
  cases f <;> simp at * <;> omega

lemma dThree (ha : 0 < a) (hab : a < b) (hbc : b < c) (f : Bool) (n : ℕ) :
    dV [a,b,c] f n = dP f (dP f (dC [a,b,c] f n a) (dC [a,b,c] f n b)) (dC [a,b,c] f n c) := by
  have h : ∀ p : DPay, (p.1 = 0 → p.2 = 0) → ∀ d > 0,
      (dStep [a,b,c] f n p d).1 = 0 → (dStep [a,b,c] f n p d).2 = 0 := by
    intro p hp d hd
    unfold dStep
    split
    · rcases (dCmp f p (dM d (dV [a,b,c] f (n-d)))).1 with e|e <;> rw [e]
      · exact hp
      simp [dM, Nat.ne_of_gt hd]
    exact hp
  have hb : 0 < b := by omega
  rw [dRec]
  simp only [List.foldl]
  rw [dExpand _ _ _ _ (show 0 < c by omega) (h _ (h _ (by simp) a ha) b hb),
    dExpand _ _ _ _ hb (h _ (by simp) a ha)]
  have : dStep [a,b,c] f n (0,0) a = dC [a,b,c] f n a := by
    by_cases e : a ≤ n
    · simp [dStep,dC,dP,dM,e,ha,show 0 < a + (dV [a,b,c] f (n-a)).2 by omega]
    simp [dStep,dC,e]
  rw [this]

lemma dSum (ha : 0 < a) (hab : a < b) (hbc : b < c) (f : Bool) (n : ℕ) :
    (dV [a,b,c] f n).1 + (dV [a,b,c] f n).2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have small : ∀ d > 0, (dC [a,b,c] f n d).1 + (dC [a,b,c] f n d).2 ≤ n := by
      intro d hd
      unfold dC
      split
      · have := ih (n-d) (by omega)
        simp only [dM]
        omega
      simp
    rw [dThree ha hab hbc]
    rcases (dCmp f (dP f (dC [a,b,c] f n a) (dC [a,b,c] f n b)) (dC [a,b,c] f n c)).1 with e|e <;> rw [e]
    · rcases (dCmp f (dC [a,b,c] f n a) (dC [a,b,c] f n b)).1 with j|j <;> rw [j]
      · exact small a ha
      exact small b (by omega)
    exact small c (by omega)

lemma dLow (ha : 0 < a) (hab : a < b) (hbc : b < c) (f : Bool) (n : ℕ) (hn : n < b) :
    (dV [a,b,c] f n).2 ≤ (dV [a,b,c] f n).1 ∧ n < 2*(dV [a,b,c] f n).1+a ∧
    (dV [a,b,c] f n).1 ≤ (dV [a,b,c] f n).2+a ∧ n < (dV [a,b,c] f n).1+(dV [a,b,c] f n).2+a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [dThree ha hab hbc]
    by_cases h : a ≤ n
    · have := ih (n-a) (by omega) (by omega)
      simp only [dC,h,show ¬ b ≤ n by omega,show ¬ c ≤ n by omega,↓reduceIte,dP,dM,
        show ¬ a+(dV [a,b,c] f (n-a)).2 < 0 by omega,show ¬ a+(dV [a,b,c] f (n-a)).2 = 0 by omega]
      omega
    simp [dC,h,show ¬ b ≤ n by omega,show ¬ c ≤ n by omega,dP] <;> omega

lemma dLarge (ha : 0 < a) (hab : a < b) (hbc : b < c) (f : Bool) (n : ℕ) (hn : b ≤ n) :
    b ≤ (dV [a,b,c] f n).1 := by
  have h := (dCmp f (dC [a,b,c] f n a) (dC [a,b,c] f n b)).2.2.1
  have k := (dCmp f (dP f (dC [a,b,c] f n a) (dC [a,b,c] f n b)) (dC [a,b,c] f n c)).2.1
  have e : b ≤ (dC [a,b,c] f n b).1 := by simp [dC,hn,dM]
  rw [dThree ha hab hbc]
  unfold dR at h k
  omega

lemma dMult (ha : 0 < a) (hab : a < b) (hbc : b < c) (f : Bool) (n : ℕ) (hn : n < b) :
    a ∣ (dV [a,b,c] f n).1 ∧ a ∣ (dV [a,b,c] f n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [dThree ha hab hbc]
    by_cases h : a ≤ n
    · have e := ih (n-a) (by omega) (by omega)
      simp only [dC,h,show ¬ b ≤ n by omega,show ¬ c ≤ n by omega,↓reduceIte,dP,dM,
        show ¬ a+(dV [a,b,c] f (n-a)).2 < 0 by omega,show ¬ a+(dV [a,b,c] f (n-a)).2 = 0 by omega]
      exact ⟨dvd_add (dvd_refl _) e.2,e.1⟩
    simp [dC,h,show ¬ b ≤ n by omega,show ¬ c ≤ n by omega,dP]

lemma dEdge (ha : 0 < a) (hab : a < b) (hbc : b < c) (f : Bool)
    (x k : ℕ) (hx : x < b) (hk : b ≤ k) (hm : x+k < c) :
    (dV [a,b,c] f (x+k)).1 < k+(dV [a,b,c] f x).1 ∨
      ((dV [a,b,c] f (x+k)).1 = k+(dV [a,b,c] f x).1 ∧ (dV [a,b,c] f (x+k)).2 = (dV [a,b,c] f x).2) := by
  have u := dLow ha hab hbc f x hx
  have aux : ∀ d > 0, d ≤ b →
      (dC [a,b,c] f (x+k) d).1 < k+(dV [a,b,c] f x).1 ∨
      ((dC [a,b,c] f (x+k) d).1 = k+(dV [a,b,c] f x).1 ∧ (dC [a,b,c] f (x+k) d).2 = (dV [a,b,c] f x).2) := by
    intro d hd db
    rw [dC,ite_eq_left (by omega)]
    simp only [dM]
    have y := dSum ha hab hbc f (x+k-d)
    by_cases j : b ≤ x+k-d
    · have := dLarge ha hab hbc f _ j
      omega
    have z := dLow ha hab hbc f (x+k-d) (by omega)
    by_cases eq : k = d
    · subst d
      rw [Nat.add_sub_cancel]
      omega
    have div := Nat.dvd_sub (dMult ha hab hbc f (x+k-d) (by omega)).2
      (dMult ha hab hbc f x hx).1
    by_cases h : (dV [a,b,c] f x).1 < (dV [a,b,c] f (x+k-d)).2
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) div
      omega
    omega
  rw [dThree ha hab hbc]
  rcases (dCmp f (dP f (dC [a,b,c] f (x+k) a) (dC [a,b,c] f (x+k) b)) (dC [a,b,c] f (x+k) c)).1 with e|e <;> rw [e]
  · rcases (dCmp f (dC [a,b,c] f (x+k) a) (dC [a,b,c] f (x+k) b)).1 with j|j <;> rw [j]
    · exact aux a ha (by omega)
    exact aux b (by omega) le_rfl
  rw [dC,ite_eq_right (by omega)]
  left
  dsimp
  omega

lemma dJump (ha : 0 < a) (hab : a < b) (hbc : b < c) (hd : 2*b ≤ c)
    (f : Bool) (n : ℕ) : dV [a,b,c] f (n+c) = dM c (dV [a,b,c] f n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := dThree ha hab hbc f n
    have r : dR f (dP f (dC [a,b,c] f n a) (dC [a,b,c] f n b)) (dV [a,b,c] f n) := by
      rw [h]
      exact (dCmp _ _ _).2.1
    have aux : ∀ d > 0, d ≤ b → (d = a ∨ d = b) → dR f (dC [a,b,c] f n d) (dV [a,b,c] f n) →
        dR f (dC [a,b,c] f (n+c) d) (dM c (dV [a,b,c] f n)) := by
      intro d pos db mem best
      rw [dC,ite_eq_left (by omega)]
      by_cases e : d ≤ n
      · rw [show n+c-d = n-d+c by omega,ih _ (by omega)]
        by_cases g : n < c
        · have S := dSum ha hab hbc f (n-d)
          left
          simp only [dM]
          by_cases h' : n-d < b
          · omega
          have Z := dLarge ha hab hbc f (n-d) (by omega)
          omega
        have J := ih (n-c) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at J
        rw [J]
        by_cases y : n-c < d
        · have E := dEdge ha hab hbc f (n-c) (c-d) (by omega) (by omega) (by omega)
          rw [show n-c+(c-d) = n-d by omega] at E
          cases f <;> simp [dR,dM] <;> omega
        have K := ih (n-c-d) (by omega)
        rw [show n-c-d+c = n-d by omega] at K
        rw [K]
        rw [dC,ite_eq_left e,K,J] at best
        have S := dThree ha hab hbc f (n-c)
        have T : dR f (dC [a,b,c] f (n-c) d) (dV [a,b,c] f (n-c)) := by
          have L := (dCmp f (dP f (dC [a,b,c] f (n-c) a) (dC [a,b,c] f (n-c) b)) (dC [a,b,c] f (n-c) c)).2.1
          rw [← S] at L
          have M : dR f (dC [a,b,c] f (n-c) d) (dP f (dC [a,b,c] f (n-c) a) (dC [a,b,c] f (n-c) b)) := by
            rcases mem with rfl|rfl
            · exact (dCmp _ _ _).2.1
            exact (dCmp _ _ _).2.2.1
          cases f <;> simp [dR] at L M ⊢ <;> omega
        rw [dC,ite_eq_left (by omega)] at T
        cases f <;> simp [dR,dM] at T ⊢ <;> omega
      have E := dLarge ha hab hbc f (n+c-d) (by omega)
      have S := dSum ha hab hbc f (n+c-d)
      left
      simp only [dM]
      omega
    have tr : ∀ p q t : DPay, dR f p q → dR f q t → dR f p t := by
      intros p q t
      cases f <;> simp [dR] <;> omega
    have A := aux a ha (by omega) (Or.inl rfl) (tr _ _ _ (dCmp _ _ _).2.1 r)
    have B := aux b (by omega) le_rfl (Or.inr rfl) (tr _ _ _ (dCmp _ _ _).2.2.1 r)
    rw [dThree ha hab hbc f (n+c),show dC [a,b,c] f (n+c) c = dM c (dV [a,b,c] f n) by simp [dC]]
    apply (dCmp _ _ _).2.2.2
    rcases (dCmp f (dC [a,b,c] f (n+c) a) (dC [a,b,c] f (n+c) b)).1 with e|e <;> rw [e] <;> assumption

lemma dBase (f : Bool) (n : ℕ) (hn : n < c) : dV [a,b,c] f n = dV [a,b] f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq : ∀ p d, dStep [a,b,c] f n p d = dStep [a,b] f n p d := by
      intro p d
      unfold dStep
      split
      · rw [ih (n-d) (by omega) (by omega)]
      rfl
    rw [dRec,dRec [a,b]]
    simp only [List.foldl,eq]
    simp [dStep,show ¬ c ≤ n by omega]

theorem wishpool_solution : wishpool_target_prop := by
  intro c b a ha hab hbc hd base n
  change ∀ i, dV [a,b] true i = dV [a,b] false i at base
  change dV [a,b,c] true n = dV [a,b,c] false n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < c
    · rw [dBase _ _ e,dBase _ _ e,base]
    have H := ih (n-c) (by omega)
    conv_lhs => rw [← Nat.sub_add_cancel (show c ≤ n by omega),dJump ha hab hbc hd]
    conv_rhs => rw [← Nat.sub_add_cancel (show c ≤ n by omega),dJump ha hab hbc hd]
    rw [H]
