import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25646

open Classical Finset

noncomputable section

theorem filter_dec_eq {α : Type*} (s : Finset α) (p q : α → Prop)
    [dp : DecidablePred p] [dq : DecidablePred q] (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p dp s = @Finset.filter α q dq s := by
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right (fun hx => h x hx)

theorem filter_card_congr {α : Type*} (s : Finset α) (p q : α → Prop)
    [dp : DecidablePred p] [dq : DecidablePred q] (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card :=
  congrArg Finset.card (filter_dec_eq s p q h)

theorem filter_dec_eq' {α : Type*} (s : Finset α) (p q : α → Prop)
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p dp s = @Finset.filter α q dq s :=
  @filter_dec_eq α s p q dp dq h

theorem filter_card_congr' {α : Type*} (s : Finset α) (p q : α → Prop)
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card :=
  congrArg Finset.card (filter_dec_eq' s p q h)

theorem sum_filter_card {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ⊕ β ≃ γ) (p : γ → Prop)
    [dp : DecidablePred p]
    [da : DecidablePred (fun a => p (e (Sum.inl a)))]
    [db : DecidablePred (fun b => p (e (Sum.inr b)))] :
    (@Finset.univ γ _ |> @Finset.filter γ p dp).card =
      (@Finset.univ α _ |> @Finset.filter α (fun a => p (e (Sum.inl a))) da).card +
      (@Finset.univ β _ |> @Finset.filter β (fun b => p (e (Sum.inr b))) db).card := by
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp e (fun c => if p c then 1 else 0), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> rfl
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs <;> rfl

theorem fin_single_card {m : ℕ} (P : Prop) [Decidable P] (k₀ : Fin m)
    (q : Fin m → Prop) [DecidablePred q] (hq : ∀ x : Fin m, q x ↔ x = k₀ ∧ P) :
    (Finset.univ.filter q).card = if P then 1 else 0 := by
  by_cases hP : P
  · have hset : Finset.univ.filter q = {k₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hq x, hP, and_true]
    rw [hset, Finset.card_singleton]
    simp [hP]
  · have hset : Finset.univ.filter q = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hq x]
      intro h; exact hP h.2
    rw [hset, Finset.card_empty]
    simp [hP]

theorem fin_empty_card {m : ℕ} (q : Fin m → Prop) [DecidablePred q] (hq : ∀ x : Fin m, ¬ q x) :
    (Finset.univ.filter q).card = 0 := by
  have hset : Finset.univ.filter q = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact hq x
  rw [hset, Finset.card_empty]

theorem bool_mod2 (b : Bool) : (if b = true then 1 else 0) % 2 = if b = true then 1 else 0 := by
  cases b <;> decide

def parityOf {n m : ℕ} (src dst : Fin m → Fin n) (F : Finset (Fin m)) (i : Fin n) : ℕ :=
  ((F.filter (fun e => src e = i)).card + (F.filter (fun e => dst e = i)).card) % 2

theorem parityOf_lt {n m : ℕ} (src dst : Fin m → Fin n) (F : Finset (Fin m)) (i : Fin n) :
    parityOf src dst F i < 2 := Nat.mod_lt _ (by decide)

def finEqv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

structure Realization (n m t : ℕ) (src dst : Fin m → Fin n) where
  V : ℕ
  H : ℕ
  l : Fin H → Fin V
  r : Fin H → Fin V
  shore : Finset (Fin V)
  port : (Fin m ⊕ (Fin n × Fin (t + 1))) ↪ Fin H
  tip : Fin n → Fin V
  hV : V + n = 5 * m + 3 * (n * (t + 1))
  hH : H + 2 * n = 6 * m + 3 * (n * (t + 1))
  hbip : ∀ e, l e ∈ shore ∧ r e ∉ shore
  hinj : Function.Injective (fun e => (l e, r e))
  hdeg : ∀ v : Fin V, (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card ≤ 3
  htipShore : ∀ i, tip i ∈ shore
  htipInj : Function.Injective tip
  htipDeg : ∀ i, (Finset.univ.filter (fun e => l e = tip i ∨ r e = tip i)).card ≤ 2
  hportL : Function.Injective (fun j => l (port j))
  hportR : Function.Injective (fun j => r (port j))
  hpendant : ∀ (a : Fin n × Fin (t + 1)) (e : Fin H),
    r e = r (port (Sum.inr a)) ↔ e = port (Sum.inr a)
  hexists : ∀ (F : Finset (Fin m)) (M : Finset (Fin n × Fin (t + 1))) (extra : Fin n → Bool),
    (∃ Y : Finset (Fin H),
      (∀ v : Fin V, (∀ a : Fin n × Fin (t + 1), v ≠ r (port (Sum.inr a))) →
        (Y.filter (fun e => l e = v ∨ r e = v)).card % 2 =
          if ∃ i : Fin n, tip i = v ∧ extra i = true then 1 else 0) ∧
      Finset.univ.filter (fun i : Fin m => port (Sum.inl i) ∈ Y) = F ∧
      Finset.univ.filter (fun a : Fin n × Fin (t + 1) => port (Sum.inr a) ∈ Y) = M) ↔
    (∀ i : Fin n,
      (parityOf src dst F i + if extra i = true then 1 else 0) % 2 =
        (M.filter (fun a => a.1 = i)).card % 2)
  hunique : ∀ (extra : Fin n → Bool) (Y₁ Y₂ : Finset (Fin H)),
    (∀ v : Fin V, (∀ a : Fin n × Fin (t + 1), v ≠ r (port (Sum.inr a))) →
      (Y₁.filter (fun e => l e = v ∨ r e = v)).card % 2 =
        if ∃ i : Fin n, tip i = v ∧ extra i = true then 1 else 0) →
    (∀ v : Fin V, (∀ a : Fin n × Fin (t + 1), v ≠ r (port (Sum.inr a))) →
      (Y₂.filter (fun e => l e = v ∨ r e = v)).card % 2 =
        if ∃ i : Fin n, tip i = v ∧ extra i = true then 1 else 0) →
    Finset.univ.filter (fun i : Fin m => port (Sum.inl i) ∈ Y₁) =
      Finset.univ.filter (fun i : Fin m => port (Sum.inl i) ∈ Y₂) →
    Finset.univ.filter (fun a : Fin n × Fin (t + 1) => port (Sum.inr a) ∈ Y₁) =
      Finset.univ.filter (fun a : Fin n × Fin (t + 1) => port (Sum.inr a) ∈ Y₂) →
    Y₁ = Y₂

section Base

abbrev LocalV (t : ℕ) := Fin (t + 1) ⊕ (Fin (t + 1) ⊕ Fin t)
abbrev LocalH (t : ℕ) := Fin (t + 1) ⊕ (Fin t ⊕ Fin t)

def eLV (t : ℕ) : LocalV t ≃ Fin (3 * t + 2) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finEqv (by omega)))

def eLH (t : ℕ) : LocalH t ≃ Fin (3 * t + 1) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finEqv (by omega)))

def eBV (n t : ℕ) : Fin n × LocalV t ≃ Fin (n * (3 * t + 2)) :=
  (Equiv.prodCongr (Equiv.refl _) (eLV t)).trans finProdFinEquiv

def eBH (n t : ℕ) : Fin n × LocalH t ≃ Fin (n * (3 * t + 1)) :=
  (Equiv.prodCongr (Equiv.refl _) (eLH t)).trans finProdFinEquiv

def baseL0 {n t : ℕ} : Fin n × LocalH t → Fin n × LocalV t
  | (i, Sum.inl j) => (i, Sum.inl j)
  | (i, Sum.inr (Sum.inl k)) => (i, Sum.inl k.castSucc)
  | (i, Sum.inr (Sum.inr k)) => (i, Sum.inl k.succ)

def baseR0 {n t : ℕ} : Fin n × LocalH t → Fin n × LocalV t
  | (i, Sum.inl j) => (i, Sum.inr (Sum.inl j))
  | (i, Sum.inr (Sum.inl k)) => (i, Sum.inr (Sum.inr k))
  | (i, Sum.inr (Sum.inr k)) => (i, Sum.inr (Sum.inr k))

def baseL (n t : ℕ) (e : Fin (n * (3 * t + 1))) : Fin (n * (3 * t + 2)) :=
  eBV n t (baseL0 ((eBH n t).symm e))

def baseR (n t : ℕ) (e : Fin (n * (3 * t + 1))) : Fin (n * (3 * t + 2)) :=
  eBV n t (baseR0 ((eBH n t).symm e))

def baseShore (n t : ℕ) : Finset (Fin (n * (3 * t + 2))) :=
  Finset.univ.filter (fun v => ((eBV n t).symm v).2.isLeft = true)

def basePort (n t : ℕ) : (Fin 0 ⊕ (Fin n × Fin (t + 1))) ↪ Fin (n * (3 * t + 1)) where
  toFun
    | Sum.inl i0 => i0.elim0
    | Sum.inr a => eBH n t (a.1, Sum.inl a.2)
  inj' a₁ a₂ h := by
    cases a₁ with
    | inl i0 => exact i0.elim0
    | inr p₁ =>
      cases a₂ with
      | inl i0 => exact i0.elim0
      | inr p₂ =>
        have h1 := Prod.mk.inj ((eBH n t).injective h)
        exact congrArg Sum.inr (Prod.ext h1.1 (Sum.inl.inj h1.2))

@[simp] theorem basePort_inr (n t : ℕ) (a : Fin n × Fin (t + 1)) :
    basePort n t (Sum.inr a) = eBH n t (a.1, Sum.inl a.2) := rfl

def baseTip (n t : ℕ) (i : Fin n) : Fin (n * (3 * t + 2)) :=
  eBV n t (i, Sum.inl 0)

def tailOdd {n t : ℕ} (M : Finset (Fin n × Fin (t + 1))) (i : Fin n) (r : ℕ) : Bool :=
  decide ((M.filter (fun a => a.1 = i ∧ r ≤ a.2.val)).card % 2 = 1)

theorem tailOdd_gt {n t : ℕ} (M : Finset (Fin n × Fin (t + 1))) (i : Fin n) (r : ℕ) (hr : t + 1 ≤ r) :
    tailOdd M i r = false := by
  have hem : M.filter (fun a => a.1 = i ∧ r ≤ a.2.val) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    intro h
    have hlt := a.2.isLt
    have hle := h.2.2
    omega
  simp [tailOdd, hem]

theorem tailOdd_step {n t : ℕ} (M : Finset (Fin n × Fin (t + 1))) (i : Fin n) (j : Fin (t + 1)) :
    tailOdd M i j.val = xor (decide ((i, j) ∈ M)) (tailOdd M i (j.val + 1)) := by
  let S₁ := M.filter (fun a => a.1 = i ∧ j.val ≤ a.2.val)
  let S₂ := M.filter (fun a => a.1 = i ∧ j.val + 1 ≤ a.2.val)
  have hjnot : (i, j) ∉ S₂ := by
    simp [S₂, Finset.mem_filter]
  have hcard : S₁.card = (if (i, j) ∈ M then 1 else 0) + S₂.card := by
    by_cases hm : (i, j) ∈ M
    · have heq : S₁ = insert (i, j) S₂ := by
        ext ⟨i', j'⟩
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨hM, rfl, hle⟩
          rcases Nat.eq_or_lt_of_le hle with h | h
          · exact Or.inl ⟨rfl, Fin.ext h.symm⟩
          · exact Or.inr ⟨hM, rfl, h⟩
        · rintro (⟨rfl, rfl⟩ | ⟨hM, rfl, hle⟩)
          · exact ⟨hm, rfl, le_rfl⟩
          · exact ⟨hM, rfl, by omega⟩
      rw [heq, Finset.card_insert_of_notMem hjnot, Nat.add_comm]
      simp [hm]
    · have heq : S₁ = S₂ := by
        ext ⟨i', j'⟩
        simp only [S₁, S₂, Finset.mem_filter]
        constructor
        · rintro ⟨hM, rfl, hle⟩
          refine ⟨hM, rfl, Nat.lt_of_le_of_ne hle ?_⟩
          intro hEq
          exact hm (by simpa [Fin.ext hEq.symm] using hM)
        · rintro ⟨hM, rfl, hle⟩
          exact ⟨hM, rfl, by omega⟩
      rw [heq]
      simp [hm]
  change decide (S₁.card % 2 = 1) = xor (decide ((i, j) ∈ M)) (decide (S₂.card % 2 = 1))
  rw [hcard]
  by_cases hm : (i, j) ∈ M <;> cases Nat.mod_two_eq_zero_or_one S₂.card with
  | inl h => simp [hm, h, Nat.add_mod]
  | inr h => simp [hm, h, Nat.add_mod]

theorem tailOdd_zero {n t : ℕ} (M : Finset (Fin n × Fin (t + 1))) (i : Fin n) :
    (if tailOdd M i 0 = true then 1 else 0) = (M.filter (fun a => a.1 = i)).card % 2 := by
  have heq : M.filter (fun a => a.1 = i ∧ 0 ≤ a.2.val) = M.filter (fun a => a.1 = i) := by
    ext a
    simp only [Finset.mem_filter, Nat.zero_le, and_true]
  change (if decide ((M.filter (fun a => a.1 = i ∧ 0 ≤ a.2.val)).card % 2 = 1) = true then 1 else 0) =
    (M.filter (fun a => a.1 = i)).card % 2
  rw [heq]
  cases Nat.mod_two_eq_zero_or_one (M.filter (fun a => a.1 = i)).card with
  | inl h => simp [h]
  | inr h => simp [h]

theorem baseL0_fst {n t : ℕ} (i : Fin n) (h : LocalH t) : (baseL0 (i, h)).1 = i := by
  cases h with
  | inl _ => rfl
  | inr h => cases h <;> rfl

theorem baseR0_fst {n t : ℕ} (i : Fin n) (h : LocalH t) : (baseR0 (i, h)).1 = i := by
  cases h with
  | inl _ => rfl
  | inr h => cases h <;> rfl

theorem baseInc_comp {n t : ℕ} (S : Finset (Fin (n * (3 * t + 1)))) (i : Fin n) (lv : LocalV t) :
    (S.filter (fun e => baseL n t e = eBV n t (i, lv) ∨ baseR n t e = eBV n t (i, lv))).card =
      (Finset.univ.filter (fun h : LocalH t =>
        eBH n t (i, h) ∈ S ∧ (baseL0 (i, h) = (i, lv) ∨ baseR0 (i, h) = (i, lv)))).card := by
  have h1 : (S.filter (fun e => baseL n t e = eBV n t (i, lv) ∨ baseR n t e = eBV n t (i, lv))).card =
      (Finset.univ.filter (fun p : Fin n × LocalH t =>
        eBH n t p ∈ S ∧ (baseL0 p = (i, lv) ∨ baseR0 p = (i, lv)))).card := by
    refine Finset.card_bij (fun e _ => (eBH n t).symm e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, baseL, baseR,
        Equiv.apply_eq_iff_eq] at he ⊢
      simpa [(eBH n t).apply_symm_apply] using he
    · intro e₁ _ e₂ _ h
      exact (eBH n t).symm.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨eBH n t p, ?_, (eBH n t).symm_apply_apply p⟩
      simp only [Finset.mem_filter, baseL, baseR, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
      exact hp
  rw [h1]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro ⟨i', h⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hi : i' = i := by
      rcases hp.2 with hL | hR
      · have := congrArg Prod.fst hL; rw [baseL0_fst] at this; exact this
      · have := congrArg Prod.fst hR; rw [baseR0_fst] at this; exact this
    subst hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hp⟩
  · intro ⟨i₁, h₁⟩ hp₁ ⟨i₂, h₂⟩ hp₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hi₁ : i₁ = i := by
      rcases hp₁.2 with hL | hR
      · have := congrArg Prod.fst hL; rw [baseL0_fst] at this; exact this
      · have := congrArg Prod.fst hR; rw [baseR0_fst] at this; exact this
    have hi₂ : i₂ = i := by
      rcases hp₂.2 with hL | hR
      · have := congrArg Prod.fst hL; rw [baseL0_fst] at this; exact this
      · have := congrArg Prod.fst hR; rw [baseR0_fst] at this; exact this
    subst hi₁; subst hi₂
    exact Prod.ext rfl hEq
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact ⟨(i, h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩

theorem baseInc_U {n t : ℕ} (S : Finset (Fin (n * (3 * t + 1)))) (i : Fin n) (k : Fin t) :
    (S.filter (fun e => baseL n t e = eBV n t (i, Sum.inr (Sum.inr k)) ∨
        baseR n t e = eBV n t (i, Sum.inr (Sum.inr k)))).card =
      (if eBH n t (i, Sum.inr (Sum.inl k)) ∈ S then 1 else 0) +
      (if eBH n t (i, Sum.inr (Sum.inr k)) ∈ S then 1 else 0) := by
  rw [baseInc_comp, sum_filter_card (Equiv.refl (LocalH t))]
  have h1 : (Finset.univ.filter (fun j : Fin (t + 1) =>
      eBH n t (i, (Equiv.refl (LocalH t)) (Sum.inl j)) ∈ S ∧
        (baseL0 (i, (Equiv.refl (LocalH t)) (Sum.inl j)) = (i, Sum.inr (Sum.inr k)) ∨
         baseR0 (i, (Equiv.refl (LocalH t)) (Sum.inl j)) = (i, Sum.inr (Sum.inr k))))).card = 0 := by
    apply fin_empty_card
    intro j ⟨_, h⟩
    rcases h with h | h <;> cases h
  rw [filter_card_congr _ _ _ (fun _ _ => Iff.rfl) |>.trans h1, Nat.zero_add,
    sum_filter_card (Equiv.refl (Fin t ⊕ Fin t))]
  congr 1
  · refine (filter_card_congr _ _ _ (fun k' _ => by rfl)).trans ?_
    refine fin_single_card (eBH n t (i, Sum.inr (Sum.inl k)) ∈ S) k _ (fun k' => ?_)
    simp only [Equiv.refl_apply, baseL0, baseR0, Prod.mk.injEq, Sum.inr.injEq,
      true_and, reduceCtorEq, false_or]
    constructor
    · rintro ⟨hm, hEq⟩; exact ⟨hEq, by simpa [hEq] using hm⟩
    · rintro ⟨rfl, hm⟩; exact ⟨hm, rfl⟩
  · refine (filter_card_congr _ _ _ (fun k' _ => by rfl)).trans ?_
    refine fin_single_card (eBH n t (i, Sum.inr (Sum.inr k)) ∈ S) k _ (fun k' => ?_)
    simp only [Equiv.refl_apply, baseL0, baseR0, Prod.mk.injEq, Sum.inr.injEq,
      true_and, reduceCtorEq, false_or]
    constructor
    · rintro ⟨hm, hEq⟩; exact ⟨hEq, by simpa [hEq] using hm⟩
    · rintro ⟨rfl, hm⟩; exact ⟨hm, rfl⟩

theorem baseInc_R {n t : ℕ} (S : Finset (Fin (n * (3 * t + 1)))) (i : Fin n) (j : Fin (t + 1)) :
    (S.filter (fun e => baseL n t e = eBV n t (i, Sum.inr (Sum.inl j)) ∨
        baseR n t e = eBV n t (i, Sum.inr (Sum.inl j)))).card =
      if eBH n t (i, Sum.inl j) ∈ S then 1 else 0 := by
  rw [baseInc_comp, sum_filter_card (Equiv.refl (LocalH t))]
  have h1 : (Finset.univ.filter (fun j' : Fin (t + 1) =>
      eBH n t (i, (Equiv.refl (LocalH t)) (Sum.inl j')) ∈ S ∧
        (baseL0 (i, (Equiv.refl (LocalH t)) (Sum.inl j')) = (i, Sum.inr (Sum.inl j)) ∨
         baseR0 (i, (Equiv.refl (LocalH t)) (Sum.inl j')) = (i, Sum.inr (Sum.inl j))))).card =
      if eBH n t (i, Sum.inl j) ∈ S then 1 else 0 := by
    refine (filter_card_congr _ _ _ (fun j' _ => by rfl)).trans ?_
    refine fin_single_card (eBH n t (i, Sum.inl j) ∈ S) j _ (fun j' => ?_)
    simp only [Equiv.refl_apply, baseL0, baseR0, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq,
      true_and, reduceCtorEq, false_or]
    constructor
    · rintro ⟨hm, hEq⟩; exact ⟨hEq, by simpa [hEq] using hm⟩
    · rintro ⟨rfl, hm⟩; exact ⟨hm, rfl⟩
  have h2 : (Finset.univ.filter (fun x : Fin t ⊕ Fin t =>
      eBH n t (i, (Equiv.refl (LocalH t)) (Sum.inr x)) ∈ S ∧
        (baseL0 (i, (Equiv.refl (LocalH t)) (Sum.inr x)) = (i, Sum.inr (Sum.inl j)) ∨
         baseR0 (i, (Equiv.refl (LocalH t)) (Sum.inr x)) = (i, Sum.inr (Sum.inl j))))).card = 0 := by
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro x _ ⟨_, h⟩
    cases x <;> rcases h with h | h <;> simp [baseL0, baseR0] at h
  rw [filter_card_congr _ _ _ (fun _ _ => Iff.rfl) |>.trans h1,
    filter_card_congr _ _ _ (fun _ _ => Iff.rfl) |>.trans h2, Nat.add_zero]

theorem baseInc_L {n t : ℕ} (S : Finset (Fin (n * (3 * t + 1)))) (i : Fin n) (j : Fin (t + 1)) :
    (S.filter (fun e => baseL n t e = eBV n t (i, Sum.inl j) ∨
        baseR n t e = eBV n t (i, Sum.inl j))).card =
      (if eBH n t (i, Sum.inl j) ∈ S then 1 else 0) +
      (if hj : j.val < t then
        if eBH n t (i, Sum.inr (Sum.inl ⟨j.val, hj⟩)) ∈ S then 1 else 0 else 0) +
      (if hj : 0 < j.val then
        if eBH n t (i, Sum.inr (Sum.inr ⟨j.val - 1, by omega⟩)) ∈ S then 1 else 0 else 0) := by
  rw [baseInc_comp, sum_filter_card (Equiv.refl (LocalH t))]
  have h1 : (Finset.univ.filter (fun j' : Fin (t + 1) =>
      eBH n t (i, (Equiv.refl (LocalH t)) (Sum.inl j')) ∈ S ∧
        (baseL0 (i, (Equiv.refl (LocalH t)) (Sum.inl j')) = (i, Sum.inl j) ∨
         baseR0 (i, (Equiv.refl (LocalH t)) (Sum.inl j')) = (i, Sum.inl j)))).card =
      if eBH n t (i, Sum.inl j) ∈ S then 1 else 0 := by
    refine (filter_card_congr _ _ _ (fun j' _ => by rfl)).trans ?_
    refine fin_single_card (eBH n t (i, Sum.inl j) ∈ S) j _ (fun j' => ?_)
    simp only [Equiv.refl_apply, baseL0, baseR0, Prod.mk.injEq, Sum.inl.injEq,
      true_and, reduceCtorEq, or_false]
    constructor
    · rintro ⟨hm, hEq⟩; exact ⟨hEq, by simpa [hEq] using hm⟩
    · rintro ⟨rfl, hm⟩; exact ⟨hm, rfl⟩
  rw [filter_card_congr _ _ _ (fun _ _ => Iff.rfl) |>.trans h1,
    sum_filter_card (Equiv.refl (Fin t ⊕ Fin t)), Nat.add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
  · by_cases hj : j.val < t
    · simp only [hj, ↓reduceDIte]
      refine (filter_card_congr _ _ _ (fun k _ => by rfl)).trans ?_
      refine fin_single_card _ ⟨j.val, hj⟩ _ (fun k => ?_)
      simp only [Equiv.refl_apply, baseL0, baseR0, Prod.mk.injEq, Sum.inl.injEq,
        true_and, reduceCtorEq, or_false]
      constructor
      · rintro ⟨hm, hk⟩
        have hkv : k = ⟨j.val, hj⟩ := Fin.ext (by simpa using congrArg Fin.val hk)
        subst hkv; exact ⟨rfl, hm⟩
      · rintro ⟨rfl, hm⟩; exact ⟨hm, Fin.ext rfl⟩
    · simp only [hj, ↓reduceDIte]
      apply fin_empty_card
      intro k ⟨_, h⟩
      rcases h with h | h
      · simp only [Equiv.refl_apply, baseL0, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
        have hlt := k.isLt
        have hval := congrArg Fin.val h
        simp only [Fin.val_castSucc] at hval
        omega
      · simp [baseR0] at h
  · by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte]
      have hjlt : j.val - 1 < t := by have := j.isLt; omega
      refine (filter_card_congr _ _ _ (fun k _ => by rfl)).trans ?_
      refine fin_single_card _ ⟨j.val - 1, hjlt⟩ _ (fun k => ?_)
      simp only [Equiv.refl_apply, baseL0, baseR0, Prod.mk.injEq, Sum.inl.injEq,
        true_and, reduceCtorEq, or_false]
      constructor
      · rintro ⟨hm, hk⟩
        have hval := congrArg Fin.val hk
        simp only [Fin.val_succ] at hval
        have hkv : k = ⟨j.val - 1, hjlt⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨hkv, hkv ▸ hm⟩
      · rintro ⟨rfl, hm⟩; exact ⟨hm, Fin.ext (by simp; omega)⟩
    · simp only [hj, ↓reduceDIte]
      apply fin_empty_card
      intro k ⟨_, h⟩
      rcases h with h | h
      · simp only [Equiv.refl_apply, baseL0, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
        have hval := congrArg Fin.val h
        simp only [Fin.val_succ] at hval
        omega
      · simp [baseR0] at h

def baseY (n t : ℕ) (M : Finset (Fin n × Fin (t + 1))) : Finset (Fin (n * (3 * t + 1))) :=
  Finset.univ.filter (fun e => match (eBH n t).symm e with
    | (i, Sum.inl j) => (i, j) ∈ M
    | (i, Sum.inr (Sum.inl k)) => tailOdd M i (k.val + 1) = true
    | (i, Sum.inr (Sum.inr k)) => tailOdd M i (k.val + 1) = true)

theorem base_char {n t : ℕ} (extra : Fin n → Bool) (M : Finset (Fin n × Fin (t + 1)))
    (Y : Finset (Fin (n * (3 * t + 1))))
    (hleg : ∀ v : Fin (n * (3 * t + 2)),
      (∀ a : Fin n × Fin (t + 1), v ≠ baseR n t (basePort n t (Sum.inr a))) →
      (Y.filter (fun e => baseL n t e = v ∨ baseR n t e = v)).card % 2 =
        if ∃ i : Fin n, baseTip n t i = v ∧ extra i = true then 1 else 0)
    (hmarks : Finset.univ.filter (fun a : Fin n × Fin (t + 1) => basePort n t (Sum.inr a) ∈ Y) = M) :
    Y = baseY n t M := by
  have hpend : ∀ (i : Fin n) (j : Fin (t + 1)), eBH n t (i, Sum.inl j) ∈ Y ↔ (i, j) ∈ M := by
    intro i j
    have hm : (i, j) ∈ M ↔ basePort n t (Sum.inr (i, j)) ∈ Y := by
      rw [← hmarks]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [basePort_inr] using hm.symm
  have hnoR : ∀ (i : Fin n) (k : Fin t) (a : Fin n × Fin (t + 1)),
      eBV n t (i, Sum.inr (Sum.inr k)) ≠ baseR n t (basePort n t (Sum.inr a)) := by
    intro i k a h
    have h1 := (eBV n t).injective h
    simp [basePort_inr, baseR, baseR0] at h1
  have hnoTipU : ∀ (i i' : Fin n) (k : Fin t),
      baseTip n t i' ≠ eBV n t (i, Sum.inr (Sum.inr k)) := by
    intro i i' k h
    have h1 := (eBV n t).injective h
    simp [baseTip] at h1
  have hpair : ∀ (i : Fin n) (k : Fin t),
      eBH n t (i, Sum.inr (Sum.inl k)) ∈ Y ↔ eBH n t (i, Sum.inr (Sum.inr k)) ∈ Y := by
    intro i k
    have hUk := hleg (eBV n t (i, Sum.inr (Sum.inr k))) (hnoR i k)
    rw [baseInc_U] at hUk
    have hnot : ¬ ∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inr (Sum.inr k)) ∧ extra i' = true := by
      rintro ⟨i', hi', _⟩
      exact hnoTipU i i' k hi'
    simp only [hnot, ↓reduceIte] at hUk
    by_cases h1 : eBH n t (i, Sum.inr (Sum.inl k)) ∈ Y <;>
      by_cases h2 : eBH n t (i, Sum.inr (Sum.inr k)) ∈ Y <;>
      simp [h1, h2] at hUk ⊢
  have hL_notR : ∀ (i : Fin n) (j : Fin (t + 1)) (a : Fin n × Fin (t + 1)),
      eBV n t (i, Sum.inl j) ≠ baseR n t (basePort n t (Sum.inr a)) := by
    intro i j a h
    have h1 := (eBV n t).injective h
    simp [basePort_inr, baseR, baseR0] at h1
  have hL_notTip : ∀ (i i' : Fin n) (j : Fin (t + 1)), j.val ≠ 0 →
      baseTip n t i' ≠ eBV n t (i, Sum.inl j) := by
    intro i i' j hj h
    have h1 := (eBV n t).injective h
    have h2 : (0 : Fin (t + 1)) = j := Sum.inl.inj (congrArg Prod.snd h1)
    exact hj (congrArg Fin.val h2.symm)
  have hconn : ∀ (d : ℕ) (i : Fin n) (k : Fin t), t - 1 - k.val ≤ d →
      (eBH n t (i, Sum.inr (Sum.inr k)) ∈ Y ↔ tailOdd M i (k.val + 1) = true) := by
    intro d
    induction d with
    | zero =>
      intro i k hd
      have hk : k.val + 1 = t := by omega
      have hl := hleg (eBV n t (i, Sum.inl k.succ)) (hL_notR i k.succ)
      have hnot : ¬ ∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inl k.succ) ∧ extra i' = true := by
        rintro ⟨i', hi', _⟩
        exact hL_notTip i i' k.succ (by simp) hi'
      simp only [hnot, ↓reduceIte] at hl
      rw [baseInc_L] at hl
      have hlt : ¬ k.succ.val < t := by simp; omega
      have hpos : 0 < k.succ.val := by simp
      simp only [hlt, hpos, ↓reduceDIte, Nat.add_zero] at hl
      have hp1 : eBH n t (i, Sum.inl k.succ) ∈ Y ↔ (i, k.succ) ∈ M := hpend i k.succ
      have hsub : (⟨k.succ.val - 1, by omega⟩ : Fin t) = k := Fin.ext (by simp)
      rw [hsub] at hl
      have hstep := tailOdd_step M i k.succ
      have hgt : tailOdd M i (k.succ.val + 1) = false := tailOdd_gt M i _ (by simp; omega)
      rw [hgt, Bool.xor_false] at hstep
      have hval : k.succ.val = k.val + 1 := by simp
      rw [hval] at hstep
      rw [hstep]
      by_cases hm : (i, k.succ) ∈ M <;> by_cases hc : eBH n t (i, Sum.inr (Sum.inr k)) ∈ Y
      · simp [hm, hc]
      · exfalso
        have hy : eBH n t (i, Sum.inl k.succ) ∈ Y := hp1.mpr hm
        simp [hy, hc] at hl
      · exfalso
        have hy : eBH n t (i, Sum.inl k.succ) ∉ Y := fun h => hm (hp1.mp h)
        simp [hy, hc] at hl
      · simp [hm, hc]
    | succ d ih =>
      intro i k hd
      rcases Nat.eq_or_lt_of_le hd with heq | hlt
      · have hkn : k.val + 1 < t := by omega
        let k' : Fin t := ⟨k.val + 1, hkn⟩
        have ihR := ih i k' (by dsimp [k']; omega)
        have ihL : eBH n t (i, Sum.inr (Sum.inl k')) ∈ Y ↔ tailOdd M i (k'.val + 1) = true :=
          (hpair i k').trans ihR
        have hl := hleg (eBV n t (i, Sum.inl k.succ)) (hL_notR i k.succ)
        have hnot : ¬ ∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inl k.succ) ∧ extra i' = true := by
          rintro ⟨i', hi', _⟩
          exact hL_notTip i i' k.succ (by simp) hi'
        simp only [hnot, ↓reduceIte] at hl
        rw [baseInc_L] at hl
        have hlt' : k.succ.val < t := by simp; exact hkn
        have hpos : 0 < k.succ.val := by simp
        simp only [hlt', hpos, ↓reduceDIte] at hl
        have hsub1 : (⟨k.succ.val, hlt'⟩ : Fin t) = k' := Fin.ext (by simp [k'])
        have hsub2 : (⟨k.succ.val - 1, by omega⟩ : Fin t) = k := Fin.ext (by simp)
        rw [hsub1, hsub2] at hl
        have hp1 : eBH n t (i, Sum.inl k.succ) ∈ Y ↔ (i, k.succ) ∈ M := hpend i k.succ
        have hstep := tailOdd_step M i k.succ
        have hkval : k.succ.val = k.val + 1 := Fin.val_succ k
        have hk'val : k'.val + 1 = k.val + 1 + 1 := by simp [k']
        rw [hkval] at hstep
        rw [hk'val] at ihL
        rw [hstep]
        by_cases h1 : (i, k.succ) ∈ M <;>
          by_cases h2 : tailOdd M i (k.val + 1 + 1) = true <;>
          by_cases h3 : eBH n t (i, Sum.inr (Sum.inr k)) ∈ Y
        · exfalso
          have hy1 : eBH n t (i, Sum.inl k.succ) ∈ Y := hp1.mpr h1
          have hy2 : eBH n t (i, Sum.inr (Sum.inl k')) ∈ Y := ihL.mpr h2
          simp [hy1, hy2, h3] at hl
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · exfalso
          have hy1 : eBH n t (i, Sum.inl k.succ) ∈ Y := hp1.mpr h1
          have hy2 : eBH n t (i, Sum.inr (Sum.inl k')) ∉ Y := fun h => h2 (ihL.mp h)
          simp [hy1, hy2, h3] at hl
        · simp [h1, h2, h3]
        · exfalso
          have hy1 : eBH n t (i, Sum.inl k.succ) ∉ Y := fun h => h1 (hp1.mp h)
          have hy2 : eBH n t (i, Sum.inr (Sum.inl k')) ∈ Y := ihL.mpr h2
          simp [hy1, hy2, h3] at hl
        · exfalso
          have hy1 : eBH n t (i, Sum.inl k.succ) ∉ Y := fun h => h1 (hp1.mp h)
          have hy2 : eBH n t (i, Sum.inr (Sum.inl k')) ∉ Y := fun h => h2 (ihL.mp h)
          simp [hy1, hy2, h3] at hl
        · simp [h1, h2, h3]
      · exact ih i k (by omega)
  ext e
  simp only [baseY, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨⟨i, h⟩, rfl⟩ := (eBH n t).surjective e
  rw [Equiv.symm_apply_apply]
  cases h with
  | inl j => exact hpend i j
  | inr h =>
    cases h with
    | inl k => exact (hpair i k).trans (hconn t i k (by omega))
    | inr k => exact hconn t i k (by omega)

theorem mod2_base_zero {P : Prop} [Decidable P] (b e : Bool)
    (hb : (if e = true then 1 else 0) = if xor (decide P) b = true then 1 else 0) :
    ((if P then 1 else 0) + (if b = true then 1 else 0)) % 2 = if e = true then 1 else 0 := by
  by_cases hP : P <;> cases b <;> cases e <;> simp_all

def baseRealization (n t : ℕ) (src dst : Fin 0 → Fin n) : Realization n 0 t src dst where
  V := n * (3 * t + 2)
  H := n * (3 * t + 1)
  l := baseL n t
  r := baseR n t
  shore := baseShore n t
  port := basePort n t
  tip := baseTip n t
  hV := by ring
  hH := by ring
  hbip e := by
    obtain ⟨⟨i, h⟩, rfl⟩ := (eBH n t).surjective e
    simp only [baseShore, baseL, baseR, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply]
    cases h with
    | inl _ => simp [baseL0, baseR0]
    | inr h => cases h <;> simp [baseL0, baseR0]
  hinj e₁ e₂ heq := by
    obtain ⟨⟨i₁, h₁⟩, rfl⟩ := (eBH n t).surjective e₁
    obtain ⟨⟨i₂, h₂⟩, rfl⟩ := (eBH n t).surjective e₂
    simp only [baseL, baseR, Equiv.symm_apply_apply, Prod.mk.injEq] at heq
    have hL := (eBV n t).injective heq.1
    have hR := (eBV n t).injective heq.2
    have hfst : (baseL0 (i₁, h₁)).1 = (baseL0 (i₂, h₂)).1 := congrArg Prod.fst hL
    rw [baseL0_fst, baseL0_fst] at hfst
    subst hfst
    congr 1
    refine Prod.ext rfl ?_
    have hl' := congrArg Prod.snd hL
    have hr' := congrArg Prod.snd hR
    cases h₁ with
    | inl j₁ =>
      cases h₂ with
      | inl j₂ =>
        simp only [baseL0, Sum.inl.injEq] at hl'
        exact congrArg Sum.inl hl'
      | inr h₂ => cases h₂ <;> simp [baseR0] at hr'
    | inr h₁ =>
      cases h₁ with
      | inl k₁ =>
        cases h₂ with
        | inl j₂ => simp [baseR0] at hr'
        | inr h₂ =>
          cases h₂ with
          | inl k₂ =>
            simp only [baseR0, Sum.inr.injEq] at hr'
            exact congrArg (fun x => Sum.inr (Sum.inl x)) hr'
          | inr k₂ =>
            simp only [baseL0, Sum.inl.injEq] at hl'
            simp only [baseR0, Sum.inr.injEq] at hr'
            subst hr'
            have hv := congrArg Fin.val hl'
            simp at hv
      | inr k₁ =>
        cases h₂ with
        | inl j₂ => simp [baseR0] at hr'
        | inr h₂ =>
          cases h₂ with
          | inl k₂ =>
            simp only [baseL0, Sum.inl.injEq] at hl'
            simp only [baseR0, Sum.inr.injEq] at hr'
            subst hr'
            have hv := congrArg Fin.val hl'
            simp at hv
          | inr k₂ =>
            simp only [baseR0, Sum.inr.injEq] at hr'
            exact congrArg (fun x => Sum.inr (Sum.inr x)) hr'
  hdeg v := by
    obtain ⟨⟨i, lv⟩, rfl⟩ := (eBV n t).surjective v
    cases lv with
    | inl j => rw [baseInc_L]; split_ifs <;> omega
    | inr lv =>
      cases lv with
      | inl j => rw [baseInc_R]; split_ifs <;> omega
      | inr k => rw [baseInc_U]; split_ifs <;> omega
  htipShore i := by
    simp [baseShore, baseTip]
  htipInj i₁ i₂ h := by
    have h1 := (eBV n t).injective h
    exact (Prod.mk.inj h1).1
  htipDeg i := by
    change (Finset.univ.filter (fun e => baseL n t e = eBV n t (i, Sum.inl 0) ∨
      baseR n t e = eBV n t (i, Sum.inl 0))).card ≤ 2
    rw [baseInc_L]
    have h0 : ¬ 0 < (0 : Fin (t + 1)).val := by simp
    simp only [h0, ↓reduceDIte, Nat.add_zero]
    split_ifs <;> omega
  hportL j₁ j₂ h := by
    cases j₁ with
    | inl i0 => exact i0.elim0
    | inr a₁ =>
      cases j₂ with
      | inl i0 => exact i0.elim0
      | inr a₂ =>
        have h1 := (eBV n t).injective h
        simp only [basePort_inr, baseL, Equiv.symm_apply_apply, baseL0, Prod.mk.injEq, Sum.inl.injEq] at h1
        exact congrArg Sum.inr (Prod.ext h1.1 h1.2)
  hportR j₁ j₂ h := by
    cases j₁ with
    | inl i0 => exact i0.elim0
    | inr a₁ =>
      cases j₂ with
      | inl i0 => exact i0.elim0
      | inr a₂ =>
        have h1 := (eBV n t).injective h
        simp only [basePort_inr, baseR, Equiv.symm_apply_apply, baseR0, Prod.mk.injEq, Sum.inr.injEq,
          Sum.inl.injEq] at h1
        exact congrArg Sum.inr (Prod.ext h1.1 h1.2)
  hpendant a e := by
    constructor
    · intro h
      obtain ⟨⟨i, lh⟩, rfl⟩ := (eBH n t).surjective e
      have h1 := (eBV n t).injective h
      simp only [basePort_inr, baseR, Equiv.symm_apply_apply] at h1
      cases lh with
      | inl j =>
        simp only [baseR0, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h1
        simp [basePort_inr, h1.1, h1.2]
      | inr x =>
        cases x <;> simp [baseR0] at h1
    · rintro rfl; rfl
  hexists F M extra := by
    have hF0 : F = ∅ := by ext i0; exact i0.elim0
    subst hF0
    constructor
    · rintro ⟨Y, hleg, _, hmarks⟩
      have hY : Y = baseY n t M := base_char extra M Y hleg hmarks
      subst hY
      intro i
      have htip := hleg (baseTip n t i) (by
        intro a h
        have h1 := (eBV n t).injective h
        simp [baseTip, basePort_inr, baseR, baseR0] at h1)
      have hl : (baseY n t M |>.filter (fun e => baseL n t e = eBV n t (i, Sum.inl 0) ∨
          baseR n t e = eBV n t (i, Sum.inl 0))).card =
          (if (i, (0 : Fin (t + 1))) ∈ M then 1 else 0) +
          (if 0 < t then if tailOdd M i 1 = true then 1 else 0 else 0) := by
        rw [baseInc_L]
        have h0 : ¬ 0 < (0 : Fin (t + 1)).val := by simp
        simp only [h0, ↓reduceDIte, Nat.add_zero, Fin.val_zero]
        by_cases ht : 0 < t <;> by_cases hm : (i, (0 : Fin (t + 1))) ∈ M <;>
          cases hto : tailOdd M i 1 <;> simp [ht, hm, hto, baseY]
      change (baseY n t M |>.filter (fun e => baseL n t e = eBV n t (i, Sum.inl 0) ∨
          baseR n t e = eBV n t (i, Sum.inl 0))).card % 2 =
          if ∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inl 0) ∧ extra i' = true then 1 else 0 at htip
      rw [hl] at htip
      have htip_rhs : (∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inl 0) ∧ extra i' = true) ↔
          extra i = true := by
        constructor
        · rintro ⟨i', hi', he⟩
          have h1 : i' = i := (Prod.mk.inj ((eBV n t).injective hi')).1
          rw [h1] at he; exact he
        · intro he; exact ⟨i, rfl, he⟩
      have hrhs : (if ∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inl 0) ∧ extra i' = true then 1 else 0) =
          if extra i = true then 1 else 0 := by
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 (htip_rhs.mp h1))
        · exact False.elim (h1 (htip_rhs.mpr h2))
        · rfl
      rw [hrhs] at htip
      have h2nd : (if 0 < t then if tailOdd M i 1 = true then 1 else 0 else 0) =
          if tailOdd M i 1 = true then 1 else 0 := by
        by_cases ht : 0 < t
        · simp [ht]
        · simp [ht, tailOdd_gt M i 1 (by omega)]
      rw [h2nd] at htip
      have hstep := tailOdd_step M i 0
      simp only [Fin.val_zero, Nat.zero_add] at hstep
      have hmod0 : ((if (i, (0 : Fin (t + 1))) ∈ M then 1 else 0) +
          (if tailOdd M i 1 = true then 1 else 0)) % 2 =
          if tailOdd M i 0 = true then 1 else 0 := by
        rw [hstep]
        by_cases hm : (i, (0 : Fin (t + 1))) ∈ M <;>
          rcases Bool.dichotomy (tailOdd M i 1) with hto | hto <;> simp [hm, hto]
      rw [hmod0, tailOdd_zero] at htip
      have hpar0 : parityOf src dst (∅ : Finset (Fin 0)) i = 0 := by simp [parityOf]
      rw [hpar0, Nat.zero_add, bool_mod2, ← htip]
    · intro hbal
      refine ⟨baseY n t M, ?_, ?_, ?_⟩
      · intro v hnotR
        obtain ⟨⟨i, lv⟩, rfl⟩ := (eBV n t).surjective v
        cases lv with
        | inr lv =>
          cases lv with
          | inl j =>
            exfalso
            exact hnotR (i, j) (by simp [basePort_inr, baseR, baseR0])
          | inr k =>
            rw [baseInc_U]
            have hnotTip : ¬ ∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inr (Sum.inr k)) ∧ extra i' = true := by
              rintro ⟨i', hi', _⟩
              have h1 := (eBV n t).injective hi'
              simp [baseTip] at h1
            simp only [hnotTip, ↓reduceIte, baseY, Finset.mem_filter, Finset.mem_univ,
              true_and, Equiv.symm_apply_apply]
            rcases Bool.dichotomy (tailOdd M i (k.val + 1)) with hto | hto <;> simp [hto]
        | inl j =>
          by_cases hj : j.val = 0
          · have hj0 : j = 0 := Fin.ext hj
            subst hj0
            rw [baseInc_L]
            have h0 : ¬ 0 < (0 : Fin (t + 1)).val := by simp
            simp only [h0, ↓reduceDIte, Nat.add_zero, Fin.val_zero]
            have hrhs : (if ∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inl 0) ∧ extra i' = true then 1 else 0) =
                if extra i = true then 1 else 0 := by
              split_ifs with h1 h2 h2
              · rfl
              · rcases h1 with ⟨i', hi', he⟩
                have h1' : i' = i := (Prod.mk.inj ((eBV n t).injective hi')).1
                rw [h1'] at he; exact False.elim (h2 he)
              · exact False.elim (h1 ⟨i, rfl, h2⟩)
              · rfl
            rw [hrhs]
            have hb := hbal i
            have hpar0 : parityOf src dst (∅ : Finset (Fin 0)) i = 0 := by simp [parityOf]
            rw [hpar0, Nat.zero_add, bool_mod2, ← tailOdd_zero] at hb
            have hstep := tailOdd_step M i 0
            simp only [Fin.val_zero, Nat.zero_add] at hstep
            rw [hstep] at hb
            by_cases ht : 0 < t
            · simp only [ht, ↓reduceDIte, baseY, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply]
              exact mod2_base_zero (tailOdd M i 1) (extra i) hb
            · simp only [ht, ↓reduceDIte, baseY, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.symm_apply_apply]
              rw [tailOdd_gt M i 1 (by omega)] at hb
              change ((if (i, (0 : Fin (t + 1))) ∈ M then 1 else 0) +
                  (if false = true then 1 else 0)) % 2 = if extra i = true then 1 else 0
              exact mod2_base_zero false (extra i) hb
          · have hnotTip : ¬ ∃ i' : Fin n, baseTip n t i' = eBV n t (i, Sum.inl j) ∧ extra i' = true := by
              rintro ⟨i', hi', _⟩
              have h1 := (eBV n t).injective hi'
              have h2 := congrArg Prod.snd h1
              simp only [baseTip] at h2
              have h3 := congrArg Fin.val (Sum.inl.inj h2)
              exact hj (by simpa using h3.symm)
            simp only [hnotTip, ↓reduceIte]
            rw [baseInc_L]
            have hpos : 0 < j.val := Nat.pos_of_ne_zero hj
            simp only [hpos, ↓reduceDIte]
            have hstep := tailOdd_step M i j
            have hsub : j.val - 1 + 1 = j.val := by omega
            by_cases hj' : j.val < t
            · by_cases hm : (i, j) ∈ M <;>
                rcases Bool.dichotomy (tailOdd M i (j.val + 1)) with hto | hto <;>
                simp [hj', hm, hto, hsub, hstep, baseY]
            · have hto := tailOdd_gt M i (j.val + 1) (by omega)
              by_cases hm : (i, j) ∈ M <;>
                simp [hj', hm, hto, hsub, hstep, baseY]
      · ext i0; exact i0.elim0
      · ext a; simp [basePort_inr, baseY]
  hunique extra Y₁ Y₂ hl₁ hl₂ _ hm := by
    have h1 := base_char extra (Finset.univ.filter (fun a => basePort n t (Sum.inr a) ∈ Y₁)) Y₁ hl₁ rfl
    have h2 := base_char extra (Finset.univ.filter (fun a => basePort n t (Sum.inr a) ∈ Y₁)) Y₂ hl₂ hm.symm
    exact h1.trans h2.symm

end Base

section Step

def src₀ {n m : ℕ} (src : Fin (m + 1) → Fin n) : Fin m → Fin n := fun i => src i.castSucc
def dst₀ {n m : ℕ} (dst : Fin (m + 1) → Fin n) : Fin m → Fin n := fun i => dst i.castSucc

def stepInV (V : ℕ) (v : Fin V) : Fin (V + 5) := finSumFinEquiv (Sum.inl v)
def stepNewV (V : ℕ) (q : Fin 5) : Fin (V + 5) := finSumFinEquiv (Sum.inr q)
def stepInH (H : ℕ) (e : Fin H) : Fin (H + 6) := finSumFinEquiv (Sum.inl e)
def stepNewH (H : ℕ) (q : Fin 6) : Fin (H + 6) := finSumFinEquiv (Sum.inr q)

theorem stepInV_inj (V : ℕ) : Function.Injective (stepInV V) :=
  finSumFinEquiv.injective.comp Sum.inl_injective

theorem stepNewV_inj (V : ℕ) : Function.Injective (stepNewV V) :=
  finSumFinEquiv.injective.comp Sum.inr_injective

theorem stepInV_ne_newV (V : ℕ) (v : Fin V) (q : Fin 5) : stepInV V v ≠ stepNewV V q := by
  intro h
  have := finSumFinEquiv.injective h
  cases this

theorem stepInH_inj (H : ℕ) : Function.Injective (stepInH H) :=
  finSumFinEquiv.injective.comp Sum.inl_injective

theorem stepNewH_inj (H : ℕ) : Function.Injective (stepNewH H) :=
  finSumFinEquiv.injective.comp Sum.inr_injective

theorem stepInH_ne_newH (H : ℕ) (e : Fin H) (q : Fin 6) : stepInH H e ≠ stepNewH H q := by
  intro h
  have := finSumFinEquiv.injective h
  cases this

def stepShore {V : ℕ} (shore : Finset (Fin V)) : Finset (Fin (V + 5)) :=
  shore.map ⟨stepInV V, stepInV_inj V⟩ ∪ {stepNewV V 1, stepNewV V 2, stepNewV V 4}

@[simp] theorem mem_stepShore_inV {V : ℕ} (shore : Finset (Fin V)) (v : Fin V) :
    stepInV V v ∈ stepShore shore ↔ v ∈ shore := by
  simp only [stepShore, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨v', hv', hv⟩ | h | h | h)
    · rw [← stepInV_inj V hv]; exact hv'
    · exact False.elim (stepInV_ne_newV V v 1 h)
    · exact False.elim (stepInV_ne_newV V v 2 h)
    · exact False.elim (stepInV_ne_newV V v 4 h)
  · intro hv; exact Or.inl ⟨v, hv, rfl⟩

@[simp] theorem mem_stepShore_newV {V : ℕ} (shore : Finset (Fin V)) (q : Fin 5) :
    stepNewV V q ∈ stepShore shore ↔ q = 1 ∨ q = 2 ∨ q = 4 := by
  simp only [stepShore, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨v, _, h⟩ | h | h | h)
    · exact False.elim (stepInV_ne_newV V v q h)
    · exact Or.inl (stepNewV_inj V h)
    · exact Or.inr (Or.inl (stepNewV_inj V h))
    · exact Or.inr (Or.inr (stepNewV_inj V h))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

def stepTip0 {n V : ℕ} (tip : Fin n → Fin V) (i : Fin n) : Fin (V + 5) := stepInV V (tip i)
def stepTip1 {n V : ℕ} (tip : Fin n → Fin V) (u₀ i : Fin n) : Fin (V + 5) :=
  if i = u₀ then stepNewV V 2 else stepTip0 tip i
def stepTip2 {n V : ℕ} (tip : Fin n → Fin V) (u₀ v₀ i : Fin n) : Fin (V + 5) :=
  if i = v₀ then stepNewV V 4 else stepTip1 tip u₀ i

def stepL {n V H : ℕ} (l : Fin H → Fin V) (tip : Fin n → Fin V) (u₀ v₀ : Fin n)
    (e' : Fin (H + 6)) : Fin (V + 5) :=
  match finSumFinEquiv.symm e' with
  | Sum.inl e => stepInV V (l e)
  | Sum.inr 0 => stepTip0 tip u₀
  | Sum.inr 1 => stepNewV V 1
  | Sum.inr 2 => stepNewV V 2
  | Sum.inr 3 => stepTip1 tip u₀ v₀
  | Sum.inr 4 => stepNewV V 4
  | Sum.inr 5 => stepNewV V 1

def stepR {V H : ℕ} (r : Fin H → Fin V) (e' : Fin (H + 6)) : Fin (V + 5) :=
  match finSumFinEquiv.symm e' with
  | Sum.inl e => stepInV V (r e)
  | Sum.inr 0 => stepNewV V 0
  | Sum.inr 1 => stepNewV V 0
  | Sum.inr 2 => stepNewV V 0
  | Sum.inr 3 => stepNewV V 3
  | Sum.inr 4 => stepNewV V 3
  | Sum.inr 5 => stepNewV V 3

@[simp] theorem stepL_inH {n V H : ℕ} (l : Fin H → Fin V) (tip : Fin n → Fin V) (u₀ v₀ : Fin n) (e : Fin H) :
    stepL l tip u₀ v₀ (stepInH H e) = stepInV V (l e) := by
  simp [stepL, stepInH]

@[simp] theorem stepR_inH {V H : ℕ} (r : Fin H → Fin V) (e : Fin H) :
    stepR r (stepInH H e) = stepInV V (r e) := by
  simp [stepR, stepInH]

@[simp] theorem stepL_newH0 {n V H : ℕ} (l : Fin H → Fin V) (tip : Fin n → Fin V) (u₀ v₀ : Fin n) :
    stepL l tip u₀ v₀ (stepNewH H 0) = stepTip0 tip u₀ := by simp [stepL, stepNewH]
@[simp] theorem stepL_newH1 {n V H : ℕ} (l : Fin H → Fin V) (tip : Fin n → Fin V) (u₀ v₀ : Fin n) :
    stepL l tip u₀ v₀ (stepNewH H 1) = stepNewV V 1 := by simp [stepL, stepNewH]
@[simp] theorem stepL_newH2 {n V H : ℕ} (l : Fin H → Fin V) (tip : Fin n → Fin V) (u₀ v₀ : Fin n) :
    stepL l tip u₀ v₀ (stepNewH H 2) = stepNewV V 2 := by simp [stepL, stepNewH]
@[simp] theorem stepL_newH3 {n V H : ℕ} (l : Fin H → Fin V) (tip : Fin n → Fin V) (u₀ v₀ : Fin n) :
    stepL l tip u₀ v₀ (stepNewH H 3) = stepTip1 tip u₀ v₀ := by simp [stepL, stepNewH]
@[simp] theorem stepL_newH4 {n V H : ℕ} (l : Fin H → Fin V) (tip : Fin n → Fin V) (u₀ v₀ : Fin n) :
    stepL l tip u₀ v₀ (stepNewH H 4) = stepNewV V 4 := by simp [stepL, stepNewH]
@[simp] theorem stepL_newH5 {n V H : ℕ} (l : Fin H → Fin V) (tip : Fin n → Fin V) (u₀ v₀ : Fin n) :
    stepL l tip u₀ v₀ (stepNewH H 5) = stepNewV V 1 := by simp [stepL, stepNewH]

@[simp] theorem stepR_newH0 {V H : ℕ} (r : Fin H → Fin V) : stepR r (stepNewH H 0) = stepNewV V 0 := by simp [stepR, stepNewH]
@[simp] theorem stepR_newH1 {V H : ℕ} (r : Fin H → Fin V) : stepR r (stepNewH H 1) = stepNewV V 0 := by simp [stepR, stepNewH]
@[simp] theorem stepR_newH2 {V H : ℕ} (r : Fin H → Fin V) : stepR r (stepNewH H 2) = stepNewV V 0 := by simp [stepR, stepNewH]
@[simp] theorem stepR_newH3 {V H : ℕ} (r : Fin H → Fin V) : stepR r (stepNewH H 3) = stepNewV V 3 := by simp [stepR, stepNewH]
@[simp] theorem stepR_newH4 {V H : ℕ} (r : Fin H → Fin V) : stepR r (stepNewH H 4) = stepNewV V 3 := by simp [stepR, stepNewH]
@[simp] theorem stepR_newH5 {V H : ℕ} (r : Fin H → Fin V) : stepR r (stepNewH H 5) = stepNewV V 3 := by simp [stepR, stepNewH]

def stepPortFun {n m t H : ℕ} (port : (Fin m ⊕ (Fin n × Fin (t + 1))) ↪ Fin H) :
    (Fin (m + 1) ⊕ (Fin n × Fin (t + 1))) → Fin (H + 6)
  | Sum.inl j => Fin.lastCases (stepNewH H 5) (fun j₀ => stepInH H (port (Sum.inl j₀))) j
  | Sum.inr a => stepInH H (port (Sum.inr a))

def stepPort {n m t H : ℕ} (port : (Fin m ⊕ (Fin n × Fin (t + 1))) ↪ Fin H) :
    (Fin (m + 1) ⊕ (Fin n × Fin (t + 1))) ↪ Fin (H + 6) where
  toFun := stepPortFun port
  inj' a b h := by
    cases a with
    | inl ja =>
      cases b with
      | inl jb =>
        refine congrArg Sum.inl ?_
        cases ja using Fin.lastCases with
        | last =>
          cases jb using Fin.lastCases with
          | last => rfl
          | cast jb₀ =>
            simp only [stepPortFun, Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact False.elim (stepInH_ne_newH H _ 5 h.symm)
        | cast ja₀ =>
          cases jb using Fin.lastCases with
          | last =>
            simp only [stepPortFun, Fin.lastCases_last, Fin.lastCases_castSucc] at h
            exact False.elim (stepInH_ne_newH H _ 5 h)
          | cast jb₀ =>
            simp only [stepPortFun, Fin.lastCases_castSucc] at h
            exact congrArg Fin.castSucc (Sum.inl.inj (port.injective (stepInH_inj H h)))
      | inr ab =>
        cases ja using Fin.lastCases with
        | last =>
          simp only [stepPortFun, Fin.lastCases_last] at h
          exact False.elim (stepInH_ne_newH H _ 5 h.symm)
        | cast ja₀ =>
          simp only [stepPortFun, Fin.lastCases_castSucc] at h
          cases port.injective (stepInH_inj H h)
    | inr aa =>
      cases b with
      | inl jb =>
        cases jb using Fin.lastCases with
        | last =>
          simp only [stepPortFun, Fin.lastCases_last] at h
          exact False.elim (stepInH_ne_newH H _ 5 h)
        | cast jb₀ =>
          simp only [stepPortFun, Fin.lastCases_castSucc] at h
          cases port.injective (stepInH_inj H h)
      | inr ab =>
        simp only [stepPortFun] at h
        exact congrArg Sum.inr (Sum.inr.inj (port.injective (stepInH_inj H h)))

@[simp] theorem stepPort_last {n m t H : ℕ} (port : (Fin m ⊕ (Fin n × Fin (t + 1))) ↪ Fin H) :
    stepPort port (Sum.inl (Fin.last m)) = stepNewH H 5 := by
  change stepPortFun port (Sum.inl (Fin.last m)) = stepNewH H 5
  simp [stepPortFun]

@[simp] theorem stepPort_castSucc {n m t H : ℕ} (port : (Fin m ⊕ (Fin n × Fin (t + 1))) ↪ Fin H)
    (j : Fin m) : stepPort port (Sum.inl j.castSucc) = stepInH H (port (Sum.inl j)) := by
  change stepPortFun port (Sum.inl j.castSucc) = stepInH H (port (Sum.inl j))
  simp [stepPortFun]

@[simp] theorem stepPort_inr {n m t H : ℕ} (port : (Fin m ⊕ (Fin n × Fin (t + 1))) ↪ Fin H)
    (a : Fin n × Fin (t + 1)) : stepPort port (Sum.inr a) = stepInH H (port (Sum.inr a)) := rfl

def eFinSucc (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun
    | Sum.inl j => j.castSucc
    | Sum.inr () => Fin.last m
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by cases x <;> simp
  right_inv y := by cases y using Fin.lastCases <;> simp

def restrictF {m : ℕ} (F' : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => j.castSucc ∈ F')

def oldExtraOf {n m : ℕ} (u₀ v₀ : Fin n) (F' : Finset (Fin (m + 1))) (extra' : Fin n → Bool)
    (i : Fin n) : Bool :=
  let b := decide (Fin.last m ∈ F')
  xor (extra' i) (xor (decide (u₀ = i) && b) (decide (v₀ = i) && b))

theorem parity_step {n m : ℕ} (src dst : Fin (m + 1) → Fin n)
    (F' : Finset (Fin (m + 1))) (extra' : Fin n → Bool) (i : Fin n) :
    (parityOf src dst F' i + if extra' i = true then 1 else 0) % 2 =
      (parityOf (src₀ src) (dst₀ dst) (restrictF F') i +
        if oldExtraOf (src (Fin.last m)) (dst (Fin.last m)) F' extra' i = true then 1 else 0) % 2 := by
  have hpart : ∀ f : Fin (m + 1) → Fin n,
      (F'.filter (fun e => f e = i)).card =
        ((restrictF F').filter (fun j => f j.castSucc = i)).card +
        (if f (Fin.last m) = i ∧ Fin.last m ∈ F' then 1 else 0) := by
    intro f
    let S₀ := (restrictF F').filter (fun j => f j.castSucc = i)
    let S₁ := F'.filter (fun e => f e = i)
    have hbij : S₀.card = (S₁.erase (Fin.last m)).card := by
      refine Finset.card_bij (fun j _ => j.castSucc) ?_ ?_ ?_
      · intro j hj
        simp only [S₀, restrictF, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne : j.castSucc ≠ Fin.last m := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          exact absurd hv (Nat.ne_of_lt j.isLt)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hj.1, hj.2⟩⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro e he
        rcases Finset.mem_erase.mp he with ⟨hne, heS⟩
        simp only [S₁, Finset.mem_filter] at heS
        cases e using Fin.lastCases with
        | last => exact False.elim (hne rfl)
        | cast j =>
          exact ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, heS.1⟩, heS.2⟩, rfl⟩
    change S₁.card = S₀.card + (if f (Fin.last m) = i ∧ Fin.last m ∈ F' then 1 else 0)
    by_cases hmem : f (Fin.last m) = i ∧ Fin.last m ∈ F'
    · have hmS : Fin.last m ∈ S₁ := Finset.mem_filter.mpr ⟨hmem.2, hmem.1⟩
      rw [← Finset.card_erase_add_one hmS, hbij]
      simp [hmem]
    · have hmS : Fin.last m ∉ S₁ :=
        fun h => hmem ⟨(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp h).1⟩
      rw [← Finset.erase_eq_of_notMem hmS, ← hbij]
      simp [hmem]
  simp only [parityOf, src₀, dst₀]
  rw [hpart src, hpart dst]
  dsimp only [oldExtraOf]
  let cS := ((restrictF F').filter (fun e => src e.castSucc = i)).card
  let cD := ((restrictF F').filter (fun e => dst e.castSucc = i)).card
  have hcS : ((restrictF F').filter (fun j => src j.castSucc = i)).card = cS :=
    filter_card_congr' _ _ _ (fun _ _ => Iff.rfl)
  have hcD : ((restrictF F').filter (fun j => dst j.castSucc = i)).card = cD :=
    filter_card_congr' _ _ _ (fun _ _ => Iff.rfl)
  rw [hcS, hcD]
  change (((cS + if src (Fin.last m) = i ∧ Fin.last m ∈ F' then 1 else 0) +
      (cD + if dst (Fin.last m) = i ∧ Fin.last m ∈ F' then 1 else 0)) % 2 +
      if extra' i = true then 1 else 0) % 2 =
    ((cS + cD) % 2 + if xor (extra' i) (xor (decide (src (Fin.last m) = i) && decide (Fin.last m ∈ F'))
      (decide (dst (Fin.last m) = i) && decide (Fin.last m ∈ F'))) = true then 1 else 0) % 2
  by_cases hlast : Fin.last m ∈ F' <;>
    by_cases hu : src (Fin.last m) = i <;>
    by_cases hv : dst (Fin.last m) = i <;>
    rcases Bool.dichotomy (extra' i) with he | he <;>
    simp [hlast, hu, hv, he] <;> omega

def stepB {n m : ℕ} (u₀ v₀ : Fin n) (F' : Finset (Fin (m + 1))) (extra' : Fin n → Bool) : Fin 6 → Bool
  | 0 => if u₀ = v₀ then extra' u₀ else xor (extra' u₀) (decide (Fin.last m ∈ F'))
  | 1 => decide (Fin.last m ∈ F')
  | 2 => if u₀ = v₀ then xor (extra' v₀) (decide (Fin.last m ∈ F')) else extra' u₀
  | 3 => xor (extra' v₀) (decide (Fin.last m ∈ F'))
  | 4 => extra' v₀
  | 5 => decide (Fin.last m ∈ F')

theorem stepInc_split {n V H : ℕ} (l : Fin H → Fin V) (r : Fin H → Fin V)
    (tip : Fin n → Fin V) (u₀ v₀ : Fin n)
    (S : Finset (Fin (H + 6))) (v' : Fin (V + 5)) :
    (S.filter (fun e' => stepL l tip u₀ v₀ e' = v' ∨ stepR r e' = v')).card =
      (Finset.univ.filter (fun e : Fin H =>
        stepInH H e ∈ S ∧ (stepInV V (l e) = v' ∨ stepInV V (r e) = v'))).card +
      ∑ q : Fin 6, if stepNewH H q ∈ S ∧
        (stepL l tip u₀ v₀ (stepNewH H q) = v' ∨ stepR r (stepNewH H q) = v') then 1 else 0 := by
  have h0 : (S.filter (fun e' => stepL l tip u₀ v₀ e' = v' ∨ stepR r e' = v')).card =
      (Finset.univ.filter (fun e' : Fin (H + 6) =>
        e' ∈ S ∧ (stepL l tip u₀ v₀ e' = v' ∨ stepR r e' = v'))).card := by
    congr 1; ext e'; simp [Finset.mem_filter]
  rw [h0, sum_filter_card finSumFinEquiv]
  congr 1
  · refine filter_card_congr _ _ _ (fun e _ => ?_)
    simp [stepInH, stepL, stepR]
  · simp only [Finset.card_filter]
    refine Finset.sum_congr rfl (fun q _ => rfl)

theorem sum_fin6 (f : Fin 6 → ℕ) :
    ∑ q : Fin 6, f q = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp [Nat.add_assoc]

theorem stepInc_oldV {n V H : ℕ} (l : Fin H → Fin V) (r : Fin H → Fin V)
    (tip : Fin n → Fin V) (u₀ v₀ : Fin n)
    (S : Finset (Fin (H + 6))) (v : Fin V) :
    (S.filter (fun e' => stepL l tip u₀ v₀ e' = stepInV V v ∨ stepR r e' = stepInV V v)).card =
      ((Finset.univ.filter (fun e : Fin H => stepInH H e ∈ S)).filter
        (fun e => l e = v ∨ r e = v)).card +
      (if v = tip u₀ ∧ stepNewH H 0 ∈ S then 1 else 0) +
      (if u₀ ≠ v₀ ∧ v = tip v₀ ∧ stepNewH H 3 ∈ S then 1 else 0) := by
  rw [stepInc_split, sum_fin6]
  have hfst : (Finset.univ.filter (fun e : Fin H =>
      stepInH H e ∈ S ∧ (stepInV V (l e) = stepInV V v ∨ stepInV V (r e) = stepInV V v))).card =
      ((Finset.univ.filter (fun e : Fin H => stepInH H e ∈ S)).filter
        (fun e => l e = v ∨ r e = v)).card := by
    refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, (stepInV_inj V).eq_iff] at he ⊢
      exact ⟨he.1, he.2⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, (stepInV_inj V).eq_iff] at he ⊢
      exact ⟨e, he, rfl⟩
  have h01 : stepNewV V 1 = stepInV V v ↔ False :=
    iff_false_intro (fun h => stepInV_ne_newV V v 1 h.symm)
  have h02 : stepNewV V 2 = stepInV V v ↔ False :=
    iff_false_intro (fun h => stepInV_ne_newV V v 2 h.symm)
  have h04 : stepNewV V 4 = stepInV V v ↔ False :=
    iff_false_intro (fun h => stepInV_ne_newV V v 4 h.symm)
  have hr0 : stepNewV V 0 = stepInV V v ↔ False :=
    iff_false_intro (fun h => stepInV_ne_newV V v 0 h.symm)
  have hr3 : stepNewV V 3 = stepInV V v ↔ False :=
    iff_false_intro (fun h => stepInV_ne_newV V v 3 h.symm)
  simp only [stepL_newH0, stepL_newH1, stepL_newH2, stepL_newH3, stepL_newH4, stepL_newH5,
    stepR_newH0, stepR_newH1, stepR_newH2, stepR_newH3, stepR_newH4, stepR_newH5,
    h01, h02, h04, hr0, hr3, or_false, and_false, ite_false]
  rw [hfst]
  have he0 : (stepTip0 tip u₀ = stepInV V v) ↔ v = tip u₀ := by
    simp only [stepTip0]; exact ⟨fun h => (stepInV_inj V h).symm, fun h => by rw [h]⟩
  have he3 : (stepTip1 tip u₀ v₀ = stepInV V v) ↔ u₀ ≠ v₀ ∧ v = tip v₀ := by
    dsimp only [stepTip1, stepTip0]
    by_cases huv : u₀ = v₀
    · simp [huv, h02]
    · simp only [Ne.symm huv, ite_false, huv, ne_eq, not_false_eq_true, true_and]
      exact ⟨fun h => (stepInV_inj V h).symm, fun h => by rw [h]⟩
  simp only [he0, he3, and_comm (a := stepNewH H 0 ∈ S), and_comm (a := stepNewH H 3 ∈ S), and_assoc]
  have hn1 : (stepNewH H 3 ∈ S ∧ u₀ ≠ v₀ ∧ v = tip v₀) ↔ (u₀ ≠ v₀ ∧ v = tip v₀ ∧ stepNewH H 3 ∈ S) := by tauto
  have hn2 : (stepNewH H 0 ∈ S ∧ v = tip u₀) ↔ (v = tip u₀ ∧ stepNewH H 0 ∈ S) := by tauto
  omega

theorem stepInc_newV {n V H : ℕ} (l : Fin H → Fin V) (r : Fin H → Fin V)
    (tip : Fin n → Fin V) (u₀ v₀ : Fin n)
    (S : Finset (Fin (H + 6))) (q₀ : Fin 5) :
    (S.filter (fun e' => stepL l tip u₀ v₀ e' = stepNewV V q₀ ∨ stepR r e' = stepNewV V q₀)).card =
      match q₀ with
      | 0 => (if stepNewH H 0 ∈ S then 1 else 0) + (if stepNewH H 1 ∈ S then 1 else 0) +
          (if stepNewH H 2 ∈ S then 1 else 0)
      | 1 => (if stepNewH H 1 ∈ S then 1 else 0) + (if stepNewH H 5 ∈ S then 1 else 0)
      | 2 => (if stepNewH H 2 ∈ S then 1 else 0) + (if u₀ = v₀ ∧ stepNewH H 3 ∈ S then 1 else 0)
      | 3 => (if stepNewH H 3 ∈ S then 1 else 0) + (if stepNewH H 4 ∈ S then 1 else 0) +
          (if stepNewH H 5 ∈ S then 1 else 0)
      | 4 => (if stepNewH H 4 ∈ S then 1 else 0) := by
  rw [stepInc_split, sum_fin6]
  have hzero : (Finset.univ.filter (fun e : Fin H =>
      stepInH H e ∈ S ∧ (stepInV V (l e) = stepNewV V q₀ ∨ stepInV V (r e) = stepNewV V q₀))).card = 0 := by
    apply fin_empty_card
    intro e ⟨_, h⟩
    rcases h with h | h
    · exact stepInV_ne_newV V (l e) q₀ h
    · exact stepInV_ne_newV V (r e) q₀ h
  rw [hzero, Nat.zero_add]
  have hn0 : ∀ i : Fin n, stepTip0 tip i ≠ stepNewV V q₀ := fun i => stepInV_ne_newV V (tip i) q₀
  have htip1 : ∀ q' : Fin 5, (stepTip1 tip u₀ v₀ = stepNewV V q') ↔ (u₀ = v₀ ∧ q' = 2) := by
    intro q'
    dsimp only [stepTip1, stepTip0]
    by_cases huv : u₀ = v₀
    · simp [huv, (stepNewV_inj V).eq_iff, eq_comm]
    · simp [Ne.symm huv, huv, stepInV_ne_newV]
  fin_cases q₀ <;>
    simp only [stepL_newH0, stepL_newH1, stepL_newH2, stepL_newH3, stepL_newH4, stepL_newH5,
      stepR_newH0, stepR_newH1, stepR_newH2, stepR_newH3, stepR_newH4, stepR_newH5,
      hn0, htip1, (stepNewV_inj V).eq_iff] <;>
    simp [and_comm]

theorem mod2_two_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (h : ((if P then 1 else 0) + (if Q then 1 else 0)) % 2 = 0) : P ↔ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

theorem mod2_one_iff_bool {P : Prop} [Decidable P] (b : Bool)
    (h : (if P then 1 else 0) % 2 = if b = true then 1 else 0) : P ↔ b = true := by
  by_cases hP : P <;> rcases Bool.dichotomy b with hb | hb <;> simp_all

theorem mod2_three_iff_xor {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (b c : Bool)
    (hQ : Q ↔ b = true) (hR : R ↔ c = true)
    (h : ((if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0)) % 2 = 0) :
    P ↔ xor b c = true := by
  by_cases hP : P <;> by_cases hQ' : Q <;> by_cases hR' : R <;>
    rcases Bool.dichotomy b with hb | hb <;> rcases Bool.dichotomy c with hc | hc <;> simp_all

theorem stepOldTip_back {n : ℕ} (u₀ v₀ i : Fin n) (extra' : Fin n → Bool) (b : Bool)
    (nOld : ℕ) (p0 p3 : Prop) [Decidable p0] [Decidable p3]
    (hp0 : p0 ↔ (if u₀ = v₀ then extra' u₀ else xor (extra' u₀) b) = true)
    (hp3 : p3 ↔ xor (extra' v₀) b = true)
    (h : (nOld + (if i = u₀ ∧ p0 then 1 else 0) +
        (if u₀ ≠ v₀ ∧ i = v₀ ∧ p3 then 1 else 0)) % 2 =
      if i ≠ v₀ ∧ i ≠ u₀ ∧ extra' i = true then 1 else 0) :
    nOld % 2 =
      if xor (extra' i) (xor (decide (u₀ = i) && b) (decide (v₀ = i) && b)) = true
      then 1 else 0 := by
  by_cases hiu : i = u₀ <;> by_cases hiv : i = v₀
  · subst hiu; subst hiv
    simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, Nat.add_zero, true_and,
      decide_true, Bool.true_and, Bool.xor_self, Bool.xor_false] at hp0 h ⊢
    by_cases hp : p0 <;> rcases Bool.dichotomy (extra' i) with he | he <;> simp_all; omega
  · subst hiu
    have hne1 : i ≠ v₀ := hiv
    have hne2 : v₀ ≠ i := fun hc => hiv hc.symm
    simp [hne1, hne2] at hp0 h ⊢
    by_cases hp : p0 <;> rcases Bool.dichotomy (extra' i) with he | he <;>
      rcases Bool.dichotomy b with hb | hb <;> simp_all <;> omega
  · subst hiv
    have hne1 : u₀ ≠ i := fun hc => hiu hc.symm
    simp [hiu, hne1] at hp3 h ⊢
    by_cases hp : p3 <;> rcases Bool.dichotomy (extra' i) with he | he <;>
      rcases Bool.dichotomy b with hb | hb <;> simp_all <;> omega
  · have hne1 : u₀ ≠ i := fun hc => hiu hc.symm
    have hne2 : v₀ ≠ i := fun hc => hiv hc.symm
    simp [hiu, hiv, hne1, hne2] at h ⊢
    exact h

theorem stepOldTip_fwd {n : ℕ} (u₀ v₀ i : Fin n) (extra' : Fin n → Bool) (b : Bool)
    (nOld : ℕ) (p0 p3 : Prop) [Decidable p0] [Decidable p3]
    (hp0 : p0 ↔ (if u₀ = v₀ then extra' u₀ else xor (extra' u₀) b) = true)
    (hp3 : p3 ↔ xor (extra' v₀) b = true)
    (h : nOld % 2 =
      if xor (extra' i) (xor (decide (u₀ = i) && b) (decide (v₀ = i) && b)) = true
      then 1 else 0) :
    (nOld + (if i = u₀ ∧ p0 then 1 else 0) +
        (if u₀ ≠ v₀ ∧ i = v₀ ∧ p3 then 1 else 0)) % 2 =
      if i ≠ v₀ ∧ i ≠ u₀ ∧ extra' i = true then 1 else 0 := by
  by_cases hiu : i = u₀ <;> by_cases hiv : i = v₀
  · subst hiu; subst hiv
    simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, Nat.add_zero, true_and,
      decide_true, Bool.true_and, Bool.xor_self, Bool.xor_false] at hp0 h ⊢
    by_cases hp : p0 <;> rcases Bool.dichotomy (extra' i) with he | he <;> simp_all; omega
  · subst hiu
    have hne1 : i ≠ v₀ := hiv
    have hne2 : v₀ ≠ i := fun hc => hiv hc.symm
    simp [hne1, hne2] at hp0 h ⊢
    by_cases hp : p0 <;> rcases Bool.dichotomy (extra' i) with he | he <;>
      rcases Bool.dichotomy b with hb | hb <;> simp_all <;> omega
  · subst hiv
    have hne1 : u₀ ≠ i := fun hc => hiu hc.symm
    simp [hiu, hne1] at hp3 h ⊢
    by_cases hp : p3 <;> rcases Bool.dichotomy (extra' i) with he | he <;>
      rcases Bool.dichotomy b with hb | hb <;> simp_all <;> omega
  · have hne1 : u₀ ≠ i := fun hc => hiu hc.symm
    have hne2 : v₀ ≠ i := fun hc => hiv hc.symm
    simp [hiu, hiv, hne1, hne2] at h ⊢
    exact h

theorem stepExtract {n m t : ℕ} (src dst : Fin (m + 1) → Fin n)
    (ih : Realization n m t (src₀ src) (dst₀ dst))
    (F' : Finset (Fin (m + 1))) (extra' : Fin n → Bool) (Y' : Finset (Fin (ih.H + 6)))
    (hleg : ∀ v' : Fin (ih.V + 5),
      (∀ a : Fin n × Fin (t + 1), v' ≠ stepR ih.r (stepPort ih.port (Sum.inr a))) →
      (Y'.filter (fun e' => stepL ih.l ih.tip (src (Fin.last m)) (dst (Fin.last m)) e' = v' ∨
        stepR ih.r e' = v')).card % 2 =
        if ∃ i : Fin n, stepTip2 ih.tip (src (Fin.last m)) (dst (Fin.last m)) i = v' ∧
          extra' i = true then 1 else 0)
    (hOld : Finset.univ.filter (fun j : Fin (m + 1) => stepPort ih.port (Sum.inl j) ∈ Y') = F') :
    (∀ q : Fin 6, stepNewH ih.H q ∈ Y' ↔
      stepB (src (Fin.last m)) (dst (Fin.last m)) F' extra' q = true) ∧
    (∀ v : Fin ih.V, (∀ a : Fin n × Fin (t + 1), v ≠ ih.r (ih.port (Sum.inr a))) →
      ((Finset.univ.filter (fun e : Fin ih.H => stepInH ih.H e ∈ Y')).filter
        (fun e => ih.l e = v ∨ ih.r e = v)).card % 2 =
        if ∃ i : Fin n, ih.tip i = v ∧
          oldExtraOf (src (Fin.last m)) (dst (Fin.last m)) F' extra' i = true
        then 1 else 0) := by
  let u₀ := src (Fin.last m)
  let v₀ := dst (Fin.last m)
  let eOld := oldExtraOf u₀ v₀ F' extra'
  let B := stepB u₀ v₀ F' extra'
  change ∀ v' : Fin (ih.V + 5),
    (∀ a : Fin n × Fin (t + 1), v' ≠ stepR ih.r (stepPort ih.port (Sum.inr a))) →
    (Y'.filter (fun e' => stepL ih.l ih.tip u₀ v₀ e' = v' ∨ stepR ih.r e' = v')).card % 2 =
      if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = v' ∧ extra' i = true then 1 else 0 at hleg
  change (∀ q : Fin 6, stepNewH ih.H q ∈ Y' ↔ B q = true) ∧
    (∀ v : Fin ih.V, (∀ a : Fin n × Fin (t + 1), v ≠ ih.r (ih.port (Sum.inr a))) →
      ((Finset.univ.filter (fun e : Fin ih.H => stepInH ih.H e ∈ Y')).filter
        (fun e => ih.l e = v ∨ ih.r e = v)).card % 2 =
        if ∃ i : Fin n, ih.tip i = v ∧ eOld i = true then 1 else 0)
  have hnotRnew : ∀ (q : Fin 5) (a : Fin n × Fin (t + 1)),
      stepNewV ih.V q ≠ stepR ih.r (stepPort ih.port (Sum.inr a)) := by
    intro q a h
    simp only [stepPort_inr, stepR_inH] at h
    exact stepInV_ne_newV _ _ _ h.symm
  have hB5 : stepNewH ih.H 5 ∈ Y' ↔ B 5 = true := by
    have hm : Fin.last m ∈ F' ↔ stepPort ih.port (Sum.inl (Fin.last m)) ∈ Y' := by
      rw [← hOld]; simp
    simpa [B, stepB, stepPort_last] using hm.symm
  have hnewAt := fun (q : Fin 5) => by
    have h := hleg (stepNewV ih.V q) (hnotRnew q)
    rw [stepInc_newV] at h
    exact h
  have hnotTip1 : ¬ ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 1 ∧ extra' i = true := by
    rintro ⟨i, hi, _⟩
    dsimp only [stepTip2, stepTip1, stepTip0] at hi
    split_ifs at hi
    · exact absurd (stepNewV_inj ih.V hi) (by decide)
    · exact absurd (stepNewV_inj ih.V hi) (by decide)
    · exact stepInV_ne_newV _ _ _ hi
  have h1 := hnewAt 1
  simp only [hnotTip1, ↓reduceIte] at h1
  have hB1 : stepNewH ih.H 1 ∈ Y' ↔ B 1 = true := (mod2_two_iff h1).trans hB5
  have htip4 : (∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 4 ∧ extra' i = true) ↔
      extra' v₀ = true := by
    constructor
    · rintro ⟨i, hi, he⟩
      dsimp only [stepTip2, stepTip1, stepTip0] at hi
      split_ifs at hi with hiv hiw
      · subst hiv; exact he
      · exact absurd (stepNewV_inj ih.V hi) (by decide)
      · exact False.elim (stepInV_ne_newV _ _ _ hi)
    · intro he; exact ⟨v₀, by simp [stepTip2], he⟩
  have h4 := hnewAt 4
  have h4_rhs : (if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 4 ∧ extra' i = true then 1 else 0) =
      if extra' v₀ = true then 1 else 0 := by
    split_ifs with ha hb hb <;> first | rfl | exact False.elim (hb (htip4.mp ha)) | exact False.elim (ha (htip4.mpr hb))
  rw [h4_rhs] at h4
  have hB4 : stepNewH ih.H 4 ∈ Y' ↔ B 4 = true := mod2_one_iff_bool (extra' v₀) h4
  have hnotTip3 : ¬ ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 3 ∧ extra' i = true := by
    rintro ⟨i, hi, _⟩
    dsimp only [stepTip2, stepTip1, stepTip0] at hi
    split_ifs at hi
    · exact absurd (stepNewV_inj ih.V hi) (by decide)
    · exact absurd (stepNewV_inj ih.V hi) (by decide)
    · exact stepInV_ne_newV _ _ _ hi
  have h3 := hnewAt 3
  simp only [hnotTip3, ↓reduceIte] at h3
  have hB3 : stepNewH ih.H 3 ∈ Y' ↔ B 3 = true :=
    mod2_three_iff_xor (extra' v₀) (decide (Fin.last m ∈ F')) hB4 hB5 h3
  have htip2 : (∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 2 ∧ extra' i = true) ↔
      (u₀ ≠ v₀ ∧ extra' u₀ = true) := by
    constructor
    · rintro ⟨i, hi, he⟩
      dsimp only [stepTip2, stepTip1, stepTip0] at hi
      split_ifs at hi with hiv hiu
      · exact absurd (stepNewV_inj ih.V hi) (by decide)
      · exact ⟨fun heq => hiv (hiu.trans heq), hiu ▸ he⟩
      · exact False.elim (stepInV_ne_newV _ _ _ hi)
    · rintro ⟨hne, he⟩; exact ⟨u₀, by simp [stepTip2, stepTip1, hne], he⟩
  have h2 := hnewAt 2
  have h2_rhs : (if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 2 ∧ extra' i = true then 1 else 0) =
      if u₀ ≠ v₀ ∧ extra' u₀ = true then 1 else 0 := by
    split_ifs with ha hb hb <;> first | rfl | exact False.elim (hb (htip2.mp ha)) | exact False.elim (ha (htip2.mpr hb))
  rw [h2_rhs] at h2
  have hB2 : stepNewH ih.H 2 ∈ Y' ↔ B 2 = true := by
    by_cases huv : u₀ = v₀
    · simp only [huv, true_and, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at h2
      have h2' : stepNewH ih.H 2 ∈ Y' ↔ stepNewH ih.H 3 ∈ Y' := mod2_two_iff h2
      simpa [B, stepB, huv] using h2'.trans hB3
    · simp only [huv, false_and, ↓reduceIte, Nat.add_zero, ne_eq, not_false_eq_true, true_and] at h2
      simpa [B, stepB, huv] using mod2_one_iff_bool (extra' u₀) h2
  have hnotTip0 : ¬ ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 0 ∧ extra' i = true := by
    rintro ⟨i, hi, _⟩
    dsimp only [stepTip2, stepTip1, stepTip0] at hi
    split_ifs at hi
    · exact absurd (stepNewV_inj ih.V hi) (by decide)
    · exact absurd (stepNewV_inj ih.V hi) (by decide)
    · exact stepInV_ne_newV _ _ _ hi
  have h0 := hnewAt 0
  simp only [hnotTip0, ↓reduceIte] at h0
  have hB0 : stepNewH ih.H 0 ∈ Y' ↔ B 0 = true := by
    have h0' := mod2_three_iff_xor (decide (Fin.last m ∈ F')) (B 2) hB1 hB2 h0
    refine h0'.trans ?_
    dsimp only [B, stepB]
    by_cases huv : u₀ = v₀
    · rw [← huv]
      simp only [↓reduceIte]
      rcases Bool.dichotomy (decide (Fin.last m ∈ F')) with hb | hb <;>
        rcases Bool.dichotomy (extra' u₀) with hu | hu <;> simp [hb, hu]
    · simp only [huv, ↓reduceIte]
      rcases Bool.dichotomy (decide (Fin.last m ∈ F')) with hb | hb <;>
        rcases Bool.dichotomy (extra' u₀) with hu | hu <;> simp [hb, hu]
  refine ⟨fun q => ?_, fun v hnotR => ?_⟩
  · fin_cases q <;> first | exact hB0 | exact hB1 | exact hB2 | exact hB3 | exact hB4 | exact hB5
  · have holdV := hleg (stepInV ih.V v) (by
      intro a ha
      apply hnotR a
      simp only [stepPort_inr, stepR_inH] at ha
      exact stepInV_inj ih.V ha)
    rw [stepInc_oldV] at holdV
    by_cases hvi : ∃ i : Fin n, ih.tip i = v
    · obtain ⟨i, hi⟩ := hvi
      subst hi
      have h1eq : (∃ i' : Fin n, stepTip2 ih.tip u₀ v₀ i' = stepInV ih.V (ih.tip i) ∧ extra' i' = true) ↔
          (i ≠ v₀ ∧ i ≠ u₀ ∧ extra' i = true) := by
        constructor
        · rintro ⟨i', hi', he⟩
          dsimp only [stepTip2, stepTip1, stepTip0] at hi'
          split_ifs at hi' with hiv hiu
          · exact False.elim (stepInV_ne_newV _ _ _ hi'.symm)
          · exact False.elim (stepInV_ne_newV _ _ _ hi'.symm)
          · have hee := ih.htipInj (stepInV_inj ih.V hi')
            subst hee
            exact ⟨hiv, hiu, he⟩
        · rintro ⟨hnv, hnu, he⟩
          exact ⟨i, by simp [stepTip2, stepTip1, stepTip0, hnv, hnu], he⟩
      have h2eq : (∃ i' : Fin n, ih.tip i' = ih.tip i ∧ eOld i' = true) ↔ eOld i = true := by
        constructor
        · rintro ⟨i', hi', he⟩; rw [ih.htipInj hi'] at he; exact he
        · intro he; exact ⟨i, rfl, he⟩
      have hr1 : (if ∃ i' : Fin n, stepTip2 ih.tip u₀ v₀ i' = stepInV ih.V (ih.tip i) ∧ extra' i' = true then 1 else 0) =
          if i ≠ v₀ ∧ i ≠ u₀ ∧ extra' i = true then 1 else 0 := by
        split_ifs with ha hb hb <;> first | rfl | exact False.elim (hb (h1eq.mp ha)) | exact False.elim (ha (h1eq.mpr hb))
      have hr2 : (if ∃ i' : Fin n, ih.tip i' = ih.tip i ∧ eOld i' = true then 1 else 0) =
          if eOld i = true then 1 else 0 := by
        split_ifs with ha hb hb <;> first | rfl | exact False.elim (hb (h2eq.mp ha)) | exact False.elim (ha (h2eq.mpr hb))
      rw [hr1] at holdV
      rw [hr2]
      simp only [ih.htipInj.eq_iff] at holdV
      exact stepOldTip_back u₀ v₀ i extra' (decide (Fin.last m ∈ F')) _ _ _ hB0 hB3 holdV
    · push Not at hvi
      have hno : ¬ ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepInV ih.V v ∧ extra' i = true := by
        rintro ⟨i, hi, _⟩
        dsimp only [stepTip2, stepTip1, stepTip0] at hi
        split_ifs at hi
        · exact stepInV_ne_newV _ _ _ hi.symm
        · exact stepInV_ne_newV _ _ _ hi.symm
        · exact hvi i (stepInV_inj ih.V hi)
      have hno2 : ¬ ∃ i : Fin n, ih.tip i = v ∧ eOld i = true := by
        rintro ⟨i, hi, _⟩; exact hvi i hi
      have hn1 : ¬ (v = ih.tip u₀ ∧ stepNewH ih.H 0 ∈ Y') := fun h => hvi u₀ h.1.symm
      have hn2 : ¬ (u₀ ≠ v₀ ∧ v = ih.tip v₀ ∧ stepNewH ih.H 3 ∈ Y') := fun h => hvi v₀ h.2.1.symm
      simp only [hn1, hn2, hno, hno2, ↓reduceIte, Nat.add_zero] at holdV ⊢
      exact holdV

def stepRealization {n m t : ℕ} (src dst : Fin (m + 1) → Fin n)
    (ih : Realization n m t (src₀ src) (dst₀ dst)) : Realization n (m + 1) t src dst where
  V := ih.V + 5
  H := ih.H + 6
  l := stepL ih.l ih.tip (src (Fin.last m)) (dst (Fin.last m))
  r := stepR ih.r
  shore := stepShore ih.shore
  port := stepPort ih.port
  tip := stepTip2 ih.tip (src (Fin.last m)) (dst (Fin.last m))
  hV := by have := ih.hV; omega
  hH := by have := ih.hH; omega
  hbip e' := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective e'
    cases x with
    | inl e =>
      change stepL _ _ _ _ (stepInH _ e) ∈ _ ∧ stepR _ (stepInH _ e) ∉ _
      simp [ih.hbip e]
    | inr q =>
      change stepL _ _ _ _ (stepNewH _ q) ∈ _ ∧ stepR _ (stepNewH _ q) ∉ _
      fin_cases q
      · simp [stepTip0, ih.htipShore]
      · simp
      · simp
      · dsimp only [stepL, stepR, stepNewH]
        simp only [Equiv.symm_apply_apply, stepTip1, stepTip0]
        split_ifs <;> simp [ih.htipShore]
      · simp
      · simp
  hinj e₁ e₂ heq := by
    let u₀ := src (Fin.last m)
    let v₀ := dst (Fin.last m)
    obtain ⟨x₁, rfl⟩ := finSumFinEquiv.surjective e₁
    obtain ⟨x₂, rfl⟩ := finSumFinEquiv.surjective e₂
    cases x₁ with
    | inl e₁ =>
      cases x₂ with
      | inl e₂ =>
        change (stepL ih.l ih.tip u₀ v₀ (stepInH ih.H e₁), stepR ih.r (stepInH ih.H e₁)) =
          (stepL ih.l ih.tip u₀ v₀ (stepInH ih.H e₂), stepR ih.r (stepInH ih.H e₂)) at heq
        have hp := Prod.mk.inj heq
        have hL : ih.l e₁ = ih.l e₂ := stepInV_inj ih.V (by simpa using hp.1)
        have hR : ih.r e₁ = ih.r e₂ := stepInV_inj ih.V (by simpa using hp.2)
        rw [ih.hinj (Prod.ext hL hR)]
      | inr q₂ =>
        exfalso
        have hr := (Prod.mk.inj heq).2
        change stepR ih.r (stepInH ih.H e₁) = stepR ih.r (stepNewH ih.H q₂) at hr
        fin_cases q₂ <;> simp at hr <;> exact stepInV_ne_newV ih.V _ _ hr
    | inr q₁ =>
      cases x₂ with
      | inl e₂ =>
        exfalso
        have hr := (Prod.mk.inj heq).2
        change stepR ih.r (stepNewH ih.H q₁) = stepR ih.r (stepInH ih.H e₂) at hr
        fin_cases q₁ <;> simp at hr <;> exact stepInV_ne_newV ih.V _ _ hr.symm
      | inr q₂ =>
        have hl := (Prod.mk.inj heq).1
        have hr := (Prod.mk.inj heq).2
        change stepL ih.l ih.tip u₀ v₀ (stepNewH ih.H q₁) =
          stepL ih.l ih.tip u₀ v₀ (stepNewH ih.H q₂) at hl
        change stepR ih.r (stepNewH ih.H q₁) = stepR ih.r (stepNewH ih.H q₂) at hr
        fin_cases q₁ <;> fin_cases q₂ <;> simp at hr hl ⊢
        all_goals
          try exact absurd (stepNewV_inj ih.V hr) (by decide)
        · exact absurd hl (stepInV_ne_newV _ _ _)
        · exact absurd hl (stepInV_ne_newV _ _ _)
        · exact absurd hl (fun h => stepInV_ne_newV _ _ _ h.symm)
        · exact absurd (stepNewV_inj ih.V hl) (by decide)
        · exact absurd hl (fun h => stepInV_ne_newV _ _ _ h.symm)
        · exact absurd (stepNewV_inj ih.V hl) (by decide)
        · dsimp only [stepTip1, stepTip0] at hl
          split_ifs at hl <;> first | exact absurd (stepNewV_inj ih.V hl) (by decide) | exact absurd hl (stepInV_ne_newV _ _ _)
        · dsimp only [stepTip1, stepTip0] at hl
          split_ifs at hl <;> first | exact absurd (stepNewV_inj ih.V hl) (by decide) | exact absurd hl (stepInV_ne_newV _ _ _)
        · dsimp only [stepTip1, stepTip0] at hl
          split_ifs at hl <;> first | exact absurd (stepNewV_inj ih.V hl) (by decide) | exact absurd hl (fun h' => stepInV_ne_newV _ _ _ h'.symm)
        · exact absurd (stepNewV_inj ih.V hl) (by decide)
        · dsimp only [stepTip1, stepTip0] at hl
          split_ifs at hl <;> first | exact absurd (stepNewV_inj ih.V hl) (by decide) | exact absurd hl (fun h' => stepInV_ne_newV _ _ _ h'.symm)
        · exact absurd (stepNewV_inj ih.V hl) (by decide)
  hdeg v' := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective v'
    cases x with
    | inl v =>
      change (Finset.univ.filter (fun e' => _ = stepInV ih.V v ∨ _ = stepInV ih.V v)).card ≤ 3
      rw [stepInc_oldV]
      by_cases htu : v = ih.tip (src (Fin.last m))
      · have hnot3 : ¬ (src (Fin.last m) ≠ dst (Fin.last m) ∧ v = ih.tip (dst (Fin.last m)) ∧
            stepNewH ih.H 3 ∈ (Finset.univ : Finset (Fin (ih.H + 6)))) := by
          rintro ⟨hne, htv, _⟩
          exact hne (ih.htipInj (htu.symm.trans htv))
        simp only [hnot3, ↓reduceIte, Nat.add_zero]
        have hd : ((Finset.univ.filter (fun e : Fin ih.H => stepInH ih.H e ∈ Finset.univ)).filter
            (fun e => ih.l e = v ∨ ih.r e = v)).card ≤ 2 := by
          rw [htu]
          exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (ih.htipDeg _)
        split_ifs <;> omega
      · simp only [htu, false_and, ↓reduceIte, Nat.add_zero]
        by_cases htv : v = ih.tip (dst (Fin.last m))
        · have hd : ((Finset.univ.filter (fun e : Fin ih.H => stepInH ih.H e ∈ Finset.univ)).filter
              (fun e => ih.l e = v ∨ ih.r e = v)).card ≤ 2 := by
            rw [htv]
            exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (ih.htipDeg _)
          split_ifs <;> omega
        · have hnot3 : ¬ (src (Fin.last m) ≠ dst (Fin.last m) ∧ v = ih.tip (dst (Fin.last m)) ∧
              stepNewH ih.H 3 ∈ (Finset.univ : Finset (Fin (ih.H + 6)))) :=
            fun h => htv h.2.1
          simp only [hnot3, ↓reduceIte, Nat.add_zero]
          exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (ih.hdeg v)
    | inr q =>
      change (Finset.univ.filter (fun e' => _ = stepNewV ih.V q ∨ _ = stepNewV ih.V q)).card ≤ 3
      rw [stepInc_newV]
      fin_cases q <;> simp <;> split_ifs <;> omega
  htipShore i := by
    dsimp only [stepTip2, stepTip1, stepTip0]
    split_ifs <;> simp [ih.htipShore]
  htipInj i₁ i₂ h := by
    dsimp only [stepTip2, stepTip1, stepTip0] at h
    by_cases hv1 : i₁ = dst (Fin.last m) <;> by_cases hv2 : i₂ = dst (Fin.last m)
    · exact hv1.trans hv2.symm
    · simp only [hv1, hv2, ↓reduceIte] at h
      by_cases hu2 : i₂ = src (Fin.last m)
      · simp [hu2] at h; exact absurd (stepNewV_inj ih.V h) (by decide)
      · simp [hu2] at h; exact False.elim (stepInV_ne_newV _ _ _ h.symm)
    · simp only [hv1, hv2, ↓reduceIte] at h
      by_cases hu1 : i₁ = src (Fin.last m)
      · simp [hu1] at h; exact absurd (stepNewV_inj ih.V h) (by decide)
      · simp [hu1] at h; exact False.elim (stepInV_ne_newV _ _ _ h)
    · simp only [hv1, hv2, ↓reduceIte] at h
      by_cases hu1 : i₁ = src (Fin.last m) <;> by_cases hu2 : i₂ = src (Fin.last m)
      · exact hu1.trans hu2.symm
      · simp [hu1, hu2] at h; exact False.elim (stepInV_ne_newV _ _ _ h.symm)
      · simp [hu1, hu2] at h; exact False.elim (stepInV_ne_newV _ _ _ h)
      · simp only [hu1, hu2, ↓reduceIte] at h
        exact ih.htipInj (stepInV_inj ih.V h)
  htipDeg i := by
    dsimp only [stepTip2, stepTip1, stepTip0]
    by_cases hv : i = dst (Fin.last m)
    · simp only [hv, ↓reduceIte]
      change (Finset.univ.filter (fun e' => _ = stepNewV ih.V 4 ∨ _ = stepNewV ih.V 4)).card ≤ 2
      rw [stepInc_newV]; simp
    · simp only [hv, ↓reduceIte]
      by_cases hu : i = src (Fin.last m)
      · simp only [hu, ↓reduceIte]
        have hne : src (Fin.last m) ≠ dst (Fin.last m) := fun h => hv (hu.trans h)
        change (Finset.univ.filter (fun e' => _ = stepNewV ih.V 2 ∨ _ = stepNewV ih.V 2)).card ≤ 2
        rw [stepInc_newV]; simp [hne]
      · simp only [hu, ↓reduceIte]
        change (Finset.univ.filter (fun e' => _ = stepInV ih.V (ih.tip i) ∨ _ = stepInV ih.V (ih.tip i))).card ≤ 2
        rw [stepInc_oldV]
        have h1 : ¬ (ih.tip i = ih.tip (src (Fin.last m)) ∧ stepNewH ih.H 0 ∈ Finset.univ) :=
          fun h => hu (ih.htipInj h.1)
        have h2 : ¬ (src (Fin.last m) ≠ dst (Fin.last m) ∧ ih.tip i = ih.tip (dst (Fin.last m)) ∧
            stepNewH ih.H 3 ∈ Finset.univ) :=
          fun h => hv (ih.htipInj h.2.1)
        simp only [h1, h2, ↓reduceIte, Nat.add_zero]
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (ih.htipDeg i)
  hportL j₁ j₂ h := by
    cases j₁ with
    | inl j₁ =>
      cases j₂ with
      | inl j₂ =>
        refine congrArg Sum.inl ?_
        cases j₁ using Fin.lastCases with
        | last =>
          cases j₂ using Fin.lastCases with
          | last => rfl
          | cast j₂₀ =>
            simp only [stepPort_last, stepPort_castSucc, stepL_newH5, stepL_inH] at h
            exact False.elim (stepInV_ne_newV _ _ _ h.symm)
        | cast j₁₀ =>
          cases j₂ using Fin.lastCases with
          | last =>
            simp only [stepPort_last, stepPort_castSucc, stepL_newH5, stepL_inH] at h
            exact False.elim (stepInV_ne_newV _ _ _ h)
          | cast j₂₀ =>
            simp only [stepPort_castSucc, stepL_inH] at h
            exact congrArg Fin.castSucc (Sum.inl.inj (ih.hportL (stepInV_inj ih.V h)))
      | inr a₂ =>
        cases j₁ using Fin.lastCases with
        | last =>
          simp only [stepPort_last, stepPort_inr, stepL_newH5, stepL_inH] at h
          exact False.elim (stepInV_ne_newV _ _ _ h.symm)
        | cast j₁₀ =>
          simp only [stepPort_castSucc, stepPort_inr, stepL_inH] at h
          cases ih.hportL (stepInV_inj ih.V h)
    | inr a₁ =>
      cases j₂ with
      | inl j₂ =>
        cases j₂ using Fin.lastCases with
        | last =>
          simp only [stepPort_inr, stepPort_last, stepL_newH5, stepL_inH] at h
          exact False.elim (stepInV_ne_newV _ _ _ h)
        | cast j₂₀ =>
          simp only [stepPort_inr, stepPort_castSucc, stepL_inH] at h
          cases ih.hportL (stepInV_inj ih.V h)
      | inr a₂ =>
        simp only [stepPort_inr, stepL_inH] at h
        exact congrArg Sum.inr (Sum.inr.inj (ih.hportL (stepInV_inj ih.V h)))
  hportR j₁ j₂ h := by
    cases j₁ with
    | inl j₁ =>
      cases j₂ with
      | inl j₂ =>
        refine congrArg Sum.inl ?_
        cases j₁ using Fin.lastCases with
        | last =>
          cases j₂ using Fin.lastCases with
          | last => rfl
          | cast j₂₀ =>
            simp only [stepPort_last, stepPort_castSucc, stepR_newH5, stepR_inH] at h
            exact False.elim (stepInV_ne_newV _ _ _ h.symm)
        | cast j₁₀ =>
          cases j₂ using Fin.lastCases with
          | last =>
            simp only [stepPort_last, stepPort_castSucc, stepR_newH5, stepR_inH] at h
            exact False.elim (stepInV_ne_newV _ _ _ h)
          | cast j₂₀ =>
            simp only [stepPort_castSucc, stepR_inH] at h
            exact congrArg Fin.castSucc (Sum.inl.inj (ih.hportR (stepInV_inj ih.V h)))
      | inr a₂ =>
        cases j₁ using Fin.lastCases with
        | last =>
          simp only [stepPort_last, stepPort_inr, stepR_newH5, stepR_inH] at h
          exact False.elim (stepInV_ne_newV _ _ _ h.symm)
        | cast j₁₀ =>
          simp only [stepPort_castSucc, stepPort_inr, stepR_inH] at h
          cases ih.hportR (stepInV_inj ih.V h)
    | inr a₁ =>
      cases j₂ with
      | inl j₂ =>
        cases j₂ using Fin.lastCases with
        | last =>
          simp only [stepPort_inr, stepPort_last, stepR_newH5, stepR_inH] at h
          exact False.elim (stepInV_ne_newV _ _ _ h)
        | cast j₂₀ =>
          simp only [stepPort_inr, stepPort_castSucc, stepR_inH] at h
          cases ih.hportR (stepInV_inj ih.V h)
      | inr a₂ =>
        simp only [stepPort_inr, stepR_inH] at h
        exact congrArg Sum.inr (Sum.inr.inj (ih.hportR (stepInV_inj ih.V h)))
  hpendant a e' := by
    simp only [stepPort_inr, stepR_inH]
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective e'
      cases x with
      | inl e =>
        change stepR ih.r (stepInH ih.H e) = _ at h
        rw [stepR_inH] at h
        have he := (ih.hpendant a e).mp (stepInV_inj ih.V h)
        rw [he]; rfl
      | inr q =>
        change stepR ih.r (stepNewH ih.H q) = _ at h
        fin_cases q <;> simp at h <;> exact False.elim (stepInV_ne_newV _ _ _ h.symm)
    · rintro rfl; simp
  hexists F' M extra' := by
    let u₀ := src (Fin.last m)
    let v₀ := dst (Fin.last m)
    let F := restrictF F'
    let eOld := oldExtraOf u₀ v₀ F' extra'
    let B := stepB u₀ v₀ F' extra'
    constructor
    · rintro ⟨Y', hleg, hOld, hMarks⟩
      obtain ⟨_, hOldLeg⟩ := stepExtract src dst ih F' extra' Y' hleg hOld
      let Y₀ := Finset.univ.filter (fun e : Fin ih.H => stepInH ih.H e ∈ Y')
      have hY₀_old : Finset.univ.filter (fun j : Fin m => ih.port (Sum.inl j) ∈ Y₀) = F := by
        ext j
        have hmem : j.castSucc ∈ F' ↔ stepPort ih.port (Sum.inl j.castSucc) ∈ Y' := by
          rw [← hOld]; simp
        simpa [Y₀, F, restrictF, stepPort_castSucc] using hmem.symm
      have hY₀_marks : Finset.univ.filter (fun a : Fin n × Fin (t + 1) => ih.port (Sum.inr a) ∈ Y₀) = M := by
        ext a
        have hmem : a ∈ M ↔ stepPort ih.port (Sum.inr a) ∈ Y' := by
          rw [← hMarks, Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩
        simpa [Y₀, stepPort_inr] using hmem.symm
      have hih := (ih.hexists F M eOld).mp ⟨Y₀, hOldLeg, hY₀_old, hY₀_marks⟩
      intro i
      rw [parity_step src dst F' extra' i]
      exact hih i
    · intro hbal
      have hbal0 : ∀ i : Fin n, (parityOf (src₀ src) (dst₀ dst) F i + if eOld i = true then 1 else 0) % 2 =
          (M.filter (fun a => a.1 = i)).card % 2 := by
        intro i
        rw [← parity_step src dst F' extra' i]
        exact hbal i
      obtain ⟨Y₀, hY₀_leg, hY₀_old, hY₀_marks⟩ := (ih.hexists F M eOld).mpr hbal0
      let Y' : Finset (Fin (ih.H + 6)) := Finset.univ.filter (fun e' =>
        match finSumFinEquiv.symm e' with
        | Sum.inl e => e ∈ Y₀
        | Sum.inr q => B q = true)
      have hIn : ∀ e : Fin ih.H, stepInH ih.H e ∈ Y' ↔ e ∈ Y₀ := by
        intro e; simp [Y', stepInH]
      have hNew : ∀ q : Fin 6, stepNewH ih.H q ∈ Y' ↔ B q = true := by
        intro q; simp [Y', stepNewH]
      have hY'_sub : Finset.univ.filter (fun e : Fin ih.H => stepInH ih.H e ∈ Y') = Y₀ := by
        ext e; simp [hIn e]
      refine ⟨Y', ?_, ?_, ?_⟩
      · intro v' hnotR'
        obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective v'
        cases x with
        | inl v =>
          change (Y'.filter (fun e' => stepL ih.l ih.tip u₀ v₀ e' = stepInV ih.V v ∨
              stepR ih.r e' = stepInV ih.V v)).card % 2 =
              if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepInV ih.V v ∧ extra' i = true then 1 else 0
          rw [stepInc_oldV, hY'_sub]
          have hlegv := hY₀_leg v (by
            intro a ha
            apply hnotR' a
            simp only [stepPort_inr, stepR_inH]
            exact congrArg (stepInV ih.V) ha)
          by_cases hvi : ∃ i : Fin n, ih.tip i = v
          · obtain ⟨i, hi⟩ := hvi
            subst hi
            have h1eq : (∃ i' : Fin n, stepTip2 ih.tip u₀ v₀ i' = stepInV ih.V (ih.tip i) ∧ extra' i' = true) ↔
                (i ≠ v₀ ∧ i ≠ u₀ ∧ extra' i = true) := by
              constructor
              · rintro ⟨i', hi', he⟩
                dsimp only [stepTip2, stepTip1, stepTip0] at hi'
                split_ifs at hi' with hiv hiu
                · exact False.elim (stepInV_ne_newV _ _ _ hi'.symm)
                · exact False.elim (stepInV_ne_newV _ _ _ hi'.symm)
                · have hee := ih.htipInj (stepInV_inj ih.V hi')
                  subst hee
                  exact ⟨hiv, hiu, he⟩
              · rintro ⟨hnv, hnu, he⟩
                exact ⟨i, by simp [stepTip2, stepTip1, stepTip0, hnv, hnu], he⟩
            have h2eq : (∃ i' : Fin n, ih.tip i' = ih.tip i ∧ eOld i' = true) ↔ eOld i = true := by
              constructor
              · rintro ⟨i', hi', he⟩; rw [ih.htipInj hi'] at he; exact he
              · intro he; exact ⟨i, rfl, he⟩
            have hr1 : (if ∃ i' : Fin n, stepTip2 ih.tip u₀ v₀ i' = stepInV ih.V (ih.tip i) ∧ extra' i' = true then 1 else 0) =
                if i ≠ v₀ ∧ i ≠ u₀ ∧ extra' i = true then 1 else 0 := by
              split_ifs with ha hb hb <;> first | rfl | exact False.elim (hb (h1eq.mp ha)) | exact False.elim (ha (h1eq.mpr hb))
            have hr2 : (if ∃ i' : Fin n, ih.tip i' = ih.tip i ∧ eOld i' = true then 1 else 0) =
                if eOld i = true then 1 else 0 := by
              split_ifs with ha hb hb <;> first | rfl | exact False.elim (hb (h2eq.mp ha)) | exact False.elim (ha (h2eq.mpr hb))
            rw [hr1]
            rw [hr2] at hlegv
            simp only [ih.htipInj.eq_iff]
            exact stepOldTip_fwd u₀ v₀ i extra' (decide (Fin.last m ∈ F')) _ _ _ (hNew 0) (hNew 3) hlegv
          · push Not at hvi
            have hno : ¬ ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepInV ih.V v ∧ extra' i = true := by
              rintro ⟨i, hi, _⟩
              dsimp only [stepTip2, stepTip1, stepTip0] at hi
              split_ifs at hi
              · exact stepInV_ne_newV _ _ _ hi.symm
              · exact stepInV_ne_newV _ _ _ hi.symm
              · exact hvi i (stepInV_inj ih.V hi)
            have hno2 : ¬ ∃ i : Fin n, ih.tip i = v ∧ eOld i = true := by
              rintro ⟨i, hi, _⟩; exact hvi i hi
            have hn1 : ¬ (v = ih.tip u₀ ∧ stepNewH ih.H 0 ∈ Y') := fun h => hvi u₀ h.1.symm
            have hn2 : ¬ (u₀ ≠ v₀ ∧ v = ih.tip v₀ ∧ stepNewH ih.H 3 ∈ Y') := fun h => hvi v₀ h.2.1.symm
            simp only [hn1, hn2, hno, ↓reduceIte, Nat.add_zero]
            simp only [hno2, ↓reduceIte] at hlegv
            exact hlegv
        | inr q₀ =>
          change (Y'.filter (fun e' => stepL ih.l ih.tip u₀ v₀ e' = stepNewV ih.V q₀ ∨
              stepR ih.r e' = stepNewV ih.V q₀)).card % 2 =
              if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V q₀ ∧ extra' i = true then 1 else 0
          rw [stepInc_newV]
          have htip4 : (∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 4 ∧ extra' i = true) ↔
              extra' v₀ = true := by
            constructor
            · rintro ⟨i, hi, he⟩
              dsimp only [stepTip2, stepTip1, stepTip0] at hi
              split_ifs at hi with hiv hiw
              · subst hiv; exact he
              · exact absurd (stepNewV_inj ih.V hi) (by decide)
              · exact False.elim (stepInV_ne_newV _ _ _ hi)
            · intro he; exact ⟨v₀, by simp [stepTip2], he⟩
          have htip2 : (∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 2 ∧ extra' i = true) ↔
              (u₀ ≠ v₀ ∧ extra' u₀ = true) := by
            constructor
            · rintro ⟨i, hi, he⟩
              dsimp only [stepTip2, stepTip1, stepTip0] at hi
              split_ifs at hi with hiv hiu
              · exact absurd (stepNewV_inj ih.V hi) (by decide)
              · exact ⟨fun heq => hiv (hiu.trans heq), hiu ▸ he⟩
              · exact False.elim (stepInV_ne_newV _ _ _ hi)
            · rintro ⟨hne, he⟩; exact ⟨u₀, by simp [stepTip2, stepTip1, hne], he⟩
          fin_cases q₀
          · change _ = if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 0 ∧ extra' i = true then 1 else 0
            have hnot : ¬ ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 0 ∧ extra' i = true := by
              rintro ⟨i, hi, _⟩
              dsimp only [stepTip2, stepTip1, stepTip0] at hi
              split_ifs at hi
              · exact absurd (stepNewV_inj ih.V hi) (by decide)
              · exact absurd (stepNewV_inj ih.V hi) (by decide)
              · exact stepInV_ne_newV _ _ _ hi
            simp only [hnot, ↓reduceIte, hNew 0, hNew 1, hNew 2, B, stepB]
            by_cases huv : u₀ = v₀
            · simp only [huv, ↓reduceIte]
              rcases Bool.dichotomy (decide (Fin.last m ∈ F')) with hb | hb <;>
                rcases Bool.dichotomy (extra' v₀) with he0 | he0 <;> simp [hb, he0]
            · rcases Bool.dichotomy (decide (Fin.last m ∈ F')) with hb | hb <;>
                rcases Bool.dichotomy (extra' u₀) with he0 | he0 <;> simp [huv, hb, he0]
          · change _ = if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 1 ∧ extra' i = true then 1 else 0
            have hnot : ¬ ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 1 ∧ extra' i = true := by
              rintro ⟨i, hi, _⟩
              dsimp only [stepTip2, stepTip1, stepTip0] at hi
              split_ifs at hi
              · exact absurd (stepNewV_inj ih.V hi) (by decide)
              · exact absurd (stepNewV_inj ih.V hi) (by decide)
              · exact stepInV_ne_newV _ _ _ hi
            simp only [hnot, ↓reduceIte, hNew 1, hNew 5, B, stepB]
            rcases Bool.dichotomy (decide (Fin.last m ∈ F')) with hb | hb <;> simp [hb]
          · change _ = if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 2 ∧ extra' i = true then 1 else 0
            have hr2 : (if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 2 ∧ extra' i = true then 1 else 0) =
                if u₀ ≠ v₀ ∧ extra' u₀ = true then 1 else 0 := by
              split_ifs with ha hb hb <;> first | rfl | exact False.elim (hb (htip2.mp ha)) | exact False.elim (ha (htip2.mpr hb))
            rw [hr2]
            simp only [hNew 2, hNew 3, B, stepB]
            by_cases huv : u₀ = v₀
            · simp only [huv, ↓reduceIte]
              rcases Bool.dichotomy (decide (Fin.last m ∈ F')) with hb | hb <;>
                rcases Bool.dichotomy (extra' v₀) with he0 | he0 <;> simp [hb, he0]
            · rcases Bool.dichotomy (decide (Fin.last m ∈ F')) with hb | hb <;>
                rcases Bool.dichotomy (extra' u₀) with he0 | he0 <;> simp [huv, hb, he0]
          · change _ = if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 3 ∧ extra' i = true then 1 else 0
            have hnot : ¬ ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 3 ∧ extra' i = true := by
              rintro ⟨i, hi, _⟩
              dsimp only [stepTip2, stepTip1, stepTip0] at hi
              split_ifs at hi
              · exact absurd (stepNewV_inj ih.V hi) (by decide)
              · exact absurd (stepNewV_inj ih.V hi) (by decide)
              · exact stepInV_ne_newV _ _ _ hi
            simp only [hnot, ↓reduceIte, hNew 3, hNew 4, hNew 5, B, stepB]
            rcases Bool.dichotomy (decide (Fin.last m ∈ F')) with hb | hb <;>
              rcases Bool.dichotomy (extra' v₀) with he1 | he1 <;> simp [hb, he1]
          · change _ = if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 4 ∧ extra' i = true then 1 else 0
            have hr4 : (if ∃ i : Fin n, stepTip2 ih.tip u₀ v₀ i = stepNewV ih.V 4 ∧ extra' i = true then 1 else 0) =
                if extra' v₀ = true then 1 else 0 := by
              split_ifs with ha hb hb <;> first | rfl | exact False.elim (hb (htip4.mp ha)) | exact False.elim (ha (htip4.mpr hb))
            rw [hr4]
            simp only [hNew 4, B, stepB]
            rcases Bool.dichotomy (extra' v₀) with he1 | he1 <;> simp [he1]
      · ext j
        cases j using Fin.lastCases with
        | last => simp [stepPort_last, hNew 5, B, stepB]
        | cast j₀ =>
          have hm : j₀ ∈ F ↔ j₀.castSucc ∈ F' := by simp [F, restrictF]
          have hm2 : ih.port (Sum.inl j₀) ∈ Y₀ ↔ j₀ ∈ F := by rw [← hY₀_old]; simp
          simp [stepPort_castSucc, hIn, hm2, hm]
      · ext a
        have hm : ih.port (Sum.inr a) ∈ Y₀ ↔ a ∈ M := by rw [← hY₀_marks]; simp
        simp [stepPort_inr, hIn, hm]
  hunique extra' Y₁ Y₂ hl₁ hl₂ hOld hMarks := by
    let u₀ := src (Fin.last m)
    let v₀ := dst (Fin.last m)
    let F' := Finset.univ.filter (fun j : Fin (m + 1) => stepPort ih.port (Sum.inl j) ∈ Y₁)
    let eOld := oldExtraOf u₀ v₀ F' extra'
    obtain ⟨hNew₁, hLeg₁⟩ := stepExtract src dst ih F' extra' Y₁ hl₁ rfl
    obtain ⟨hNew₂, hLeg₂⟩ := stepExtract src dst ih F' extra' Y₂ hl₂ hOld.symm
    let Y₁₀ := Finset.univ.filter (fun e : Fin ih.H => stepInH ih.H e ∈ Y₁)
    let Y₂₀ := Finset.univ.filter (fun e : Fin ih.H => stepInH ih.H e ∈ Y₂)
    have hOld₀ : Finset.univ.filter (fun j : Fin m => ih.port (Sum.inl j) ∈ Y₁₀) =
        Finset.univ.filter (fun j : Fin m => ih.port (Sum.inl j) ∈ Y₂₀) := by
      ext j
      have hm : stepPort ih.port (Sum.inl j.castSucc) ∈ Y₁ ↔ stepPort ih.port (Sum.inl j.castSucc) ∈ Y₂ := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          Iff.of_eq (congrArg (j.castSucc ∈ ·) hOld)
      simpa only [Y₁₀, Y₂₀, stepPort_castSucc, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    have hMarks₀ : Finset.univ.filter (fun a : Fin n × Fin (t + 1) => ih.port (Sum.inr a) ∈ Y₁₀) =
        Finset.univ.filter (fun a : Fin n × Fin (t + 1) => ih.port (Sum.inr a) ∈ Y₂₀) := by
      ext a
      have hm : stepPort ih.port (Sum.inr a) ∈ Y₁ ↔ stepPort ih.port (Sum.inr a) ∈ Y₂ := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          Iff.of_eq (congrArg (a ∈ ·) hMarks)
      simpa only [Y₁₀, Y₂₀, stepPort_inr, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    have hEq₀ := ih.hunique eOld Y₁₀ Y₂₀ hLeg₁ hLeg₂ hOld₀ hMarks₀
    ext e'
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective e'
    cases x with
    | inl e =>
      change stepInH ih.H e ∈ Y₁ ↔ stepInH ih.H e ∈ Y₂
      have hm : e ∈ Y₁₀ ↔ e ∈ Y₂₀ := Iff.of_eq (congrArg (e ∈ ·) hEq₀)
      simpa only [Y₁₀, Y₂₀, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    | inr q =>
      change stepNewH ih.H q ∈ Y₁ ↔ stepNewH ih.H q ∈ Y₂
      exact (hNew₁ q).trans (hNew₂ q).symm

def buildRealization (n m t : ℕ) : (src dst : Fin m → Fin n) → Realization n m t src dst :=
  Nat.rec (fun src dst => baseRealization n t src dst)
    (fun _ ih src dst => stepRealization src dst (ih (src₀ src) (dst₀ dst))) m

end Step

section Count

theorem slice_filter_card {n t : ℕ} (A : Finset (Fin n × Fin (t + 1))) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∈ A)).card =
      (A.filter (fun a => a.1 = i)).card := by
  refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩
  · intro j₁ _ j₂ _ h
    exact (Prod.mk.inj h).2
  · intro ⟨i', j⟩ ha
    simp only [Finset.mem_filter] at ha
    obtain ⟨hm, hi⟩ := ha
    subst hi
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm⟩, rfl⟩

theorem main_proof : (
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ (n m t : Nat) (src dst : Fin m → Fin n),
  let T := Fin n × Fin (t+1)
  let z := n*(t+1)
  let parity := fun (F : Finset (Fin m)) (i : Fin n) =>
    ((F.filter (fun e => src e = i)).card + (F.filter (fun e => dst e = i)).card) % 2
  ∃ (V H : Nat) (l r : Fin H → Fin V) (shore : Finset (Fin V))
      (port : (Fin m ⊕ T) ↪ Fin H),
    V+n = 5*m+3*z ∧ H+2*n = 6*m+3*z ∧
    (∀ e, l e ∈ shore ∧ r e ∉ shore) ∧ Function.Injective (fun e => (l e,r e)) ∧
    (∀ v : Fin V, (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card ≤ 3) ∧
    Function.Injective (fun j => l (port j)) ∧ Function.Injective (fun j => r (port j)) ∧
    (∀ (a : T) (e : Fin H), r e = r (port (Sum.inr a)) ↔ e = port (Sum.inr a)) ∧
    let marks := fun (Y : Finset (Fin H)) => Finset.univ.filter (fun a : T => port (Sum.inr a) ∈ Y)
    let old := fun (Y : Finset (Fin H)) => Finset.univ.filter (fun i : Fin m => port (Sum.inl i) ∈ Y)
    let legal := fun (Y : Finset (Fin H)) => ∀ v : Fin V,
      (∀ a : T, v ≠ r (port (Sum.inr a))) → (Y.filter (fun e => l e = v ∨ r e = v)).card % 2 = 0
    ∀ (F : Finset (Fin m)) (S w : Finset T),
      let holes := Finset.univ.filter (fun i : Fin n => ∃ j : Fin (t+1), (i,j) ∉ S)
      let wanted := fun (i : Fin n) => (w.filter (fun a => a.1 = i)).card % 2
      (Finset.univ.filter (fun Y : Finset (Fin H) =>
        legal Y ∧ old Y = F ∧ marks Y ∩ S = w ∩ S)).card =
        if ∀ i : Fin n, i ∉ holes → parity F i = wanted i
        then 2^(z - S.card - holes.card) else 0
  ) := by
  intro n m t src dst
  let R := buildRealization n m t src dst
  refine ⟨R.V, R.H, R.l, R.r, R.shore, R.port, R.hV, R.hH, R.hbip, R.hinj,
    fun v => le_of_eq_of_le (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl)) (R.hdeg v),
    R.hportL, R.hportR, R.hpendant, ?_⟩
  dsimp only
  intro F S w
  let T := Fin n × Fin (t + 1)
  let holes := Finset.univ.filter (fun i : Fin n => ∃ j : Fin (t + 1), (i, j) ∉ S)
  let wanted := fun (i : Fin n) => (w.filter (fun a => a.1 = i)).card % 2
  let marks := fun (Y : Finset (Fin R.H)) => Finset.univ.filter (fun a : T => R.port (Sum.inr a) ∈ Y)
  let old := fun (Y : Finset (Fin R.H)) => Finset.univ.filter (fun i : Fin m => R.port (Sum.inl i) ∈ Y)
  let legal := fun (Y : Finset (Fin R.H)) => ∀ v : Fin R.V,
    (∀ a : T, v ≠ R.r (R.port (Sum.inr a))) → (Y.filter (fun e => R.l e = v ∨ R.r e = v)).card % 2 = 0
  have hzero : ∀ v : Fin R.V, (if ∃ i : Fin n, R.tip i = v ∧ (fun _ => false) i = true then 1 else 0) = 0 := by
    intro v
    simp
  let validM := Finset.univ.filter (fun M : Finset T =>
    M ∩ S = w ∩ S ∧ ∀ i : Fin n, parityOf src dst F i = (M.filter (fun a => a.1 = i)).card % 2)
  have hbij₁ : (Finset.univ.filter (fun Y : Finset (Fin R.H) =>
      legal Y ∧ old Y = F ∧ marks Y ∩ S = w ∩ S)).card = validM.card := by
    refine Finset.card_bij (fun Y _ => marks Y) ?_ ?_ ?_
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
      obtain ⟨hlegY, hOldY, hMarksY⟩ := hY
      have hleg' : ∀ v : Fin R.V, (∀ a : T, v ≠ R.r (R.port (Sum.inr a))) →
          (Y.filter (fun e => R.l e = v ∨ R.r e = v)).card % 2 =
            if ∃ i : Fin n, R.tip i = v ∧ (fun _ => false) i = true then 1 else 0 := by
        intro v hv
        rw [hzero v]
        exact (congrArg (· % 2) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))).trans (hlegY v hv)
      have hOld' : Finset.univ.filter (fun i : Fin m => R.port (Sum.inl i) ∈ Y) = F :=
        (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl)).trans hOldY
      have hMarks' : Finset.univ.filter (fun a : T => R.port (Sum.inr a) ∈ Y) = marks Y :=
        filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl)
      have hbal := (R.hexists F (marks Y) (fun _ => false)).mp ⟨Y, hleg', hOld', hMarks'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, validM]
      refine ⟨hMarksY, fun i => ?_⟩
      have hi := hbal i
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
      rw [Nat.mod_eq_of_lt (parityOf_lt src dst F i)] at hi
      simpa using hi
    · intro Y₁ hY₁ Y₂ hY₂ hmEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY₁ hY₂
      have hl₁ : ∀ v : Fin R.V, (∀ a : T, v ≠ R.r (R.port (Sum.inr a))) →
          (Y₁.filter (fun e => R.l e = v ∨ R.r e = v)).card % 2 =
            if ∃ i : Fin n, R.tip i = v ∧ (fun _ => false) i = true then 1 else 0 := by
        intro v hv
        rw [hzero v]
        exact (congrArg (· % 2) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))).trans (hY₁.1 v hv)
      have hl₂ : ∀ v : Fin R.V, (∀ a : T, v ≠ R.r (R.port (Sum.inr a))) →
          (Y₂.filter (fun e => R.l e = v ∨ R.r e = v)).card % 2 =
            if ∃ i : Fin n, R.tip i = v ∧ (fun _ => false) i = true then 1 else 0 := by
        intro v hv
        rw [hzero v]
        exact (congrArg (· % 2) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))).trans (hY₂.1 v hv)
      have hOld₁ : Finset.univ.filter (fun i : Fin m => R.port (Sum.inl i) ∈ Y₁) =
          Finset.univ.filter (fun i : Fin m => R.port (Sum.inl i) ∈ Y₂) :=
        (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl)).trans (hY₁.2.1.trans hY₂.2.1.symm) |>.trans
          (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl))
      have hMarks₁ : Finset.univ.filter (fun a : T => R.port (Sum.inr a) ∈ Y₁) =
          Finset.univ.filter (fun a : T => R.port (Sum.inr a) ∈ Y₂) :=
        (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl)).trans hmEq |>.trans
          (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl))
      exact R.hunique (fun _ => false) Y₁ Y₂ hl₁ hl₂ hOld₁ hMarks₁
    · intro M hM
      simp only [validM, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      have hbal : ∀ i : Fin n, (parityOf src dst F i + if (fun _ => false) i = true then 1 else 0) % 2 =
          (M.filter (fun a => a.1 = i)).card % 2 := by
        intro i
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.mod_eq_of_lt (parityOf_lt src dst F i)]
        exact (hM.2 i).trans (congrArg (· % 2) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl)))
      obtain ⟨Y, hleg, hOld, hMarks⟩ := (R.hexists F M (fun _ => false)).mpr hbal
      refine ⟨Y, ?_, (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl)).trans hMarks⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl)).trans hOld, ?_⟩
      · intro v hv
        exact (congrArg (· % 2) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))).trans
          ((hleg v hv).trans (hzero v))
      · have hmk : marks Y = M := (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl)).trans hMarks
        rw [hmk]
        exact hM.1
  let sliceM (A : Finset T) (i : Fin n) : Finset (Fin (t + 1)) :=
    Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∈ A)
  let goodFiber (i : Fin n) : Finset (Finset (Fin (t + 1))) :=
    Finset.univ.filter (fun A : Finset (Fin (t + 1)) =>
      (∀ j : Fin (t + 1), (i, j) ∈ S → (j ∈ A ↔ (i, j) ∈ w)) ∧
      A.card % 2 = parityOf src dst F i)
  have hbij₂ : validM.card = (Fintype.piFinset goodFiber).card := by
    refine Finset.card_bij (fun M _ => sliceM M) ?_ ?_ ?_
    · intro M hM
      simp only [validM, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      rw [Fintype.mem_piFinset]
      intro i
      simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun j hj => ?_, ?_⟩
      · have hmem : (i, j) ∈ M ∩ S ↔ (i, j) ∈ w ∩ S := by rw [hM.1]
        simp only [Finset.mem_inter, hj, and_true] at hmem
        simpa [sliceM] using hmem
      · rw [slice_filter_card]
        exact (congrArg (· % 2) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))).trans (hM.2 i).symm
    · intro M₁ _ M₂ _ hEq
      ext ⟨i, j⟩
      have h1 : j ∈ sliceM M₁ i ↔ j ∈ sliceM M₂ i := by rw [hEq]
      simpa [sliceM] using h1
    · intro A hA
      rw [Fintype.mem_piFinset] at hA
      let M : Finset T := Finset.univ.filter (fun a : T => a.2 ∈ A a.1)
      have hslice : sliceM M = A := by
        funext i; ext j; simp [sliceM, M]
      refine ⟨M, ?_, hslice⟩
      simp only [validM, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun i => ?_⟩
      · ext ⟨i, j⟩
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, M]
        constructor
        · rintro ⟨hjA, hjS⟩
          have hgi := (Finset.mem_filter.mp (hA i)).2.1 j hjS
          exact ⟨hgi.mp hjA, hjS⟩
        · rintro ⟨hjw, hjS⟩
          have hgi := (Finset.mem_filter.mp (hA i)).2.1 j hjS
          exact ⟨hgi.mpr hjw, hjS⟩
      · have hcard : (M.filter (fun a => a.1 = i)).card = (sliceM M i).card := by
          rw [← slice_filter_card]
        rw [hcard, hslice]
        exact (Finset.mem_filter.mp (hA i)).2.2.symm
  refine (filter_card_congr' (Finset.univ : Finset (Finset (Fin R.H))) _
    (fun Y => legal Y ∧ old Y = F ∧ marks Y ∩ S = w ∩ S) (fun Y _ => ?_)).trans
    (hbij₁.trans (hbij₂.trans ?_))
  · refine and_congr ?_ (and_congr ?_ ?_)
    · exact forall₂_congr (fun v _ =>
        Iff.of_eq (congrArg (fun k => k % 2 = 0) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))))
    · exact Iff.of_eq (congrArg (· = F) (filter_dec_eq' _ _ _ (fun _ _ => Iff.rfl)))
    · constructor
      · intro h
        ext a
        have ha := Finset.ext_iff.mp h a
        simp only [marks, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
      · intro h
        ext a
        have ha := Finset.ext_iff.mp h a
        simp only [marks, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
  · rw [Fintype.card_piFinset]
    split_ifs with hcond
    · have hcond' : ∀ i : Fin n, i ∉ holes → parityOf src dst F i = wanted i := by
        intro i hi
        have hc := hcond i (fun h => hi (by
          simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          exact h))
        refine Eq.trans ?_ (hc.trans ?_)
        · dsimp only [parityOf]
          exact congrArg (· % 2) (congrArg₂ (· + ·)
            (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))
            (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl)))
        · dsimp only [wanted]
          exact congrArg (· % 2) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))
      have hfiber : ∀ i : Fin n, (goodFiber i).card =
          2 ^ (if i ∈ holes then (Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∉ S)).card - 1 else 0) := by
        intro i
        by_cases hi : i ∈ holes
        · conv_rhs => simp only [hi, ↓reduceIte]
          let Ui := Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∉ S)
          have hUi_ne : Ui.Nonempty := by
            simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            obtain ⟨j, hj⟩ := hi
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          let j₀ := hUi_ne.choose
          have hj₀ : j₀ ∈ Ui := hUi_ne.choose_spec
          have hj₀S : (i, j₀) ∉ S := (Finset.mem_filter.mp hj₀).2
          let U' := Ui.erase j₀
          let baseWi := Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∈ S ∧ (i, j) ∈ w)
          have hdisj : ∀ B ∈ U'.powerset, Disjoint baseWi B ∧ j₀ ∉ baseWi ∪ B := by
            intro B hB
            have hBsub : B ⊆ U' := Finset.mem_powerset.mp hB
            refine ⟨Finset.disjoint_left.mpr (fun x hx hxB => ?_), ?_⟩
            · have hx1 := (Finset.mem_filter.mp hx).2.1
              have hx2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (hBsub hxB)).2).2
              exact hx2 hx1
            · simp only [Finset.mem_union, not_or]
              refine ⟨fun hm => hj₀S (Finset.mem_filter.mp hm).2.1, fun hm => ?_⟩
              exact (Finset.mem_erase.mp (hBsub hm)).1 rfl
          let mkA (B : Finset (Fin (t + 1))) : Finset (Fin (t + 1)) :=
            if (baseWi ∪ B).card % 2 = parityOf src dst F i then baseWi ∪ B else insert j₀ (baseWi ∪ B)
          have hbij_i : (goodFiber i).card = U'.powerset.card := by
            refine Finset.card_bij (fun B _ => mkA B) ?_ ?_ ?_ |>.symm
            · intro B hB
              obtain ⟨_, hjnot⟩ := hdisj B hB
              have hBsub : B ⊆ U' := Finset.mem_powerset.mp hB
              simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hpar : (baseWi ∪ B).card % 2 = parityOf src dst F i
              · simp only [mkA, hpar, ↓reduceIte, and_true]
                intro j hjS
                have hjnotB : j ∉ B := fun hb => (Finset.mem_filter.mp (Finset.mem_erase.mp (hBsub hb)).2).2 hjS
                simp [baseWi, hjS, hjnotB]
              · simp only [mkA, hpar, ↓reduceIte]
                refine ⟨fun j hjS => ?_, ?_⟩
                · have hjnotB : j ∉ B := fun hb => (Finset.mem_filter.mp (Finset.mem_erase.mp (hBsub hb)).2).2 hjS
                  have hne : j ≠ j₀ := fun h => hj₀S (h ▸ hjS)
                  simp [baseWi, hjS, hjnotB, hne]
                · rw [Finset.card_insert_of_notMem hjnot]
                  have hlt := parityOf_lt src dst F i
                  omega
            · intro B₁ hB₁ B₂ hB₂ hEq
              have hinv : ∀ B ∈ U'.powerset, mkA B ∩ U' = B := by
                intro B hB
                have hBsub : B ⊆ U' := Finset.mem_powerset.mp hB
                ext x
                simp only [Finset.mem_inter]
                constructor
                · rintro ⟨hxM, hxU⟩
                  have hne : x ≠ j₀ := (Finset.mem_erase.mp hxU).1
                  have hxS : (i, x) ∉ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hxU).2).2
                  dsimp only [mkA] at hxM
                  split_ifs at hxM
                  · rcases Finset.mem_union.mp hxM with hxW | hxB
                    · exact False.elim (hxS (Finset.mem_filter.mp hxW).2.1)
                    · exact hxB
                  · rcases Finset.mem_insert.mp hxM with rfl | hxU'
                    · exact False.elim (hne rfl)
                    · rcases Finset.mem_union.mp hxU' with hxW | hxB
                      · exact False.elim (hxS (Finset.mem_filter.mp hxW).2.1)
                      · exact hxB
                · intro hxB
                  refine ⟨?_, hBsub hxB⟩
                  dsimp only [mkA]
                  split_ifs <;> simp [Finset.mem_union, Finset.mem_insert, hxB]
              rw [← hinv B₁ hB₁, ← hinv B₂ hB₂, hEq]
            · intro A hA
              simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hA
              let B := A ∩ U'
              have hB : B ∈ U'.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
              refine ⟨B, hB, ?_⟩
              have hdec : baseWi ∪ B = A.erase j₀ := by
                ext x
                simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_inter, baseWi, B, U', Ui,
                  Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨hxS, hxw⟩ | ⟨hxA, hne, _⟩)
                  · exact ⟨fun h => hj₀S (h ▸ hxS), (hA.1 x hxS).mpr hxw⟩
                  · exact ⟨hne, hxA⟩
                · rintro ⟨hne, hxA⟩
                  by_cases hxS : (i, x) ∈ S
                  · exact Or.inl ⟨hxS, (hA.1 x hxS).mp hxA⟩
                  · exact Or.inr ⟨hxA, hne, hxS⟩
              by_cases hjA : j₀ ∈ A
              · have hcardA : (baseWi ∪ B).card + 1 = A.card := by
                  rw [hdec]
                  exact Finset.card_erase_add_one hjA
                have hne : (baseWi ∪ B).card % 2 ≠ parityOf src dst F i := by
                  have := hA.2
                  omega
                dsimp only [mkA]; rw [if_neg hne, hdec, Finset.insert_erase hjA]
              · have hdec2 : baseWi ∪ B = A := by
                  rw [hdec, Finset.erase_eq_of_notMem hjA]
                have heq : (baseWi ∪ B).card % 2 = parityOf src dst F i := by
                  rw [hdec2]; exact hA.2
                dsimp only [mkA]; rw [if_pos heq, hdec2]
          rw [hbij_i, Finset.card_powerset, Finset.card_erase_of_mem hj₀]
        · conv_rhs => simp only [hi, ↓reduceIte]
          have hallS : ∀ j : Fin (t + 1), (i, j) ∈ S := by
            intro j
            by_contra hnot
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hnot⟩)
          let wi := Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∈ w)
          have hsingle : goodFiber i = {wi} := by
            ext A
            simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hAgree, _⟩
              ext j
              exact (hAgree j (hallS j)).trans (by simp [wi])
            · rintro rfl
              refine ⟨fun j _ => by simp [wi], ?_⟩
              have hwi_card : wi.card = (w.filter (fun a => a.1 = i)).card := by
                rw [← slice_filter_card]
              have h2 : wi.card % 2 = wanted i := congrArg (· % 2) hwi_card
              exact h2.trans (hcond' i hi).symm
          rw [hsingle, Finset.card_singleton, pow_zero]
      rw [Finset.prod_congr rfl (fun i _ => hfiber i), Finset.prod_pow_eq_pow_sum]
      congr 1
      suffices hsum : (∑ i : Fin n, if i ∈ holes then
          (Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∉ S)).card - 1 else 0) =
          n * (t + 1) - S.card - holes.card from
        hsum.trans (congrArg (fun k => n * (t + 1) - S.card - k)
          (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl)))
      let comp (i : Fin n) := (Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∉ S)).card
      let Si_card (i : Fin n) := (Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∈ S)).card
      have hcomp_add : ∀ i : Fin n, comp i + Si_card i = t + 1 := by
        intro i
        have hsum1 : comp i + Si_card i = ∑ _j : Fin (t + 1), 1 := by
          simp only [comp, Si_card, Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases h : (i, j) ∈ S <;> simp [h]
        rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hS_sum : ∑ i : Fin n, Si_card i = S.card := by
        have h0 : ∑ i : Fin n, Si_card i = ∑ i : Fin n, (S.filter (fun a => a.1 = i)).card := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← slice_filter_card]
        rw [h0]
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        have h1 : ∀ x ∈ S, (∑ i : Fin n, if x.1 = i then 1 else 0) = 1 := by
          intro x _
          simp
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      have hcomp_sum : (∑ i : Fin n, comp i) + S.card = n * (t + 1) := by
        rw [← hS_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (fun i _ => hcomp_add i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      have hhole_sum : (∑ i : Fin n, if i ∈ holes then comp i - 1 else 0) + holes.card = ∑ i : Fin n, comp i := by
        have h1 : holes.card = ∑ i : Fin n, if i ∈ holes then 1 else 0 := by
          rw [← Finset.card_filter]
          exact congrArg Finset.card (by ext x; simp)
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : i ∈ holes
        · simp only [hi, ↓reduceIte]
          have hcpos : 1 ≤ comp i := by
            simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            obtain ⟨j, hj⟩ := hi
            exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          omega
        · simp only [hi, ↓reduceIte, Nat.add_zero]
          have hc0 : comp i = 0 := by
            apply Finset.card_eq_zero.mpr
            rw [Finset.filter_eq_empty_iff]
            intro j _ hj
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hj⟩)
          exact hc0.symm
      change (∑ i : Fin n, if i ∈ holes then comp i - 1 else 0) = n * (t + 1) - S.card - holes.card
      omega
    · have hnot' : ¬ ∀ i : Fin n, i ∉ holes → parityOf src dst F i = wanted i := by
        intro h
        apply hcond
        intro i hi
        have hi' : i ∉ holes := fun hx => hi (by
          simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx)
        have hc := h i hi'
        refine Eq.trans ?_ (hc.trans ?_)
        · dsimp only [parityOf]
          exact congrArg (· % 2) (congrArg₂ (· + ·)
            (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))
            (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl)))
        · dsimp only [wanted]
          exact congrArg (· % 2) (filter_card_congr' _ _ _ (fun _ _ => Iff.rfl))
      push Not at hnot'
      obtain ⟨i, hi, hne⟩ := hnot'
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hzero_i : goodFiber i = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A _ hA
        have hallS : ∀ j : Fin (t + 1), (i, j) ∈ S := by
          intro j
          by_contra hnot
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hnot⟩)
        have hAw : A = Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∈ w) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hA.1 j (hallS j)
        have hcardW : (Finset.univ.filter (fun j : Fin (t + 1) => (i, j) ∈ w)).card =
            (w.filter (fun a => a.1 = i)).card := by
          rw [← slice_filter_card]
        have hpar_eq : A.card % 2 = wanted i := by
          rw [hAw, hcardW]
        exact hne (hA.2.symm.trans hpar_eq)
      rw [hzero_i, Finset.card_empty]

end Count

end

end PEqualNP.Outside.L_lib_25646

theorem PEqualNP.Outside.L_lib_25646 : (
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ (n m t : Nat) (src dst : Fin m → Fin n),
  let T := Fin n × Fin (t+1)
  let z := n*(t+1)
  let parity := fun (F : Finset (Fin m)) (i : Fin n) =>
    ((F.filter (fun e => src e = i)).card + (F.filter (fun e => dst e = i)).card) % 2
  ∃ (V H : Nat) (l r : Fin H → Fin V) (shore : Finset (Fin V))
      (port : (Fin m ⊕ T) ↪ Fin H),
    V+n = 5*m+3*z ∧ H+2*n = 6*m+3*z ∧
    (∀ e, l e ∈ shore ∧ r e ∉ shore) ∧ Function.Injective (fun e => (l e,r e)) ∧
    (∀ v : Fin V, (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card ≤ 3) ∧
    Function.Injective (fun j => l (port j)) ∧ Function.Injective (fun j => r (port j)) ∧
    (∀ (a : T) (e : Fin H), r e = r (port (Sum.inr a)) ↔ e = port (Sum.inr a)) ∧
    let marks := fun (Y : Finset (Fin H)) => Finset.univ.filter (fun a : T => port (Sum.inr a) ∈ Y)
    let old := fun (Y : Finset (Fin H)) => Finset.univ.filter (fun i : Fin m => port (Sum.inl i) ∈ Y)
    let legal := fun (Y : Finset (Fin H)) => ∀ v : Fin V,
      (∀ a : T, v ≠ r (port (Sum.inr a))) → (Y.filter (fun e => l e = v ∨ r e = v)).card % 2 = 0
    ∀ (F : Finset (Fin m)) (S w : Finset T),
      let holes := Finset.univ.filter (fun i : Fin n => ∃ j : Fin (t+1), (i,j) ∉ S)
      let wanted := fun (i : Fin n) => (w.filter (fun a => a.1 = i)).card % 2
      (Finset.univ.filter (fun Y : Finset (Fin H) =>
        legal Y ∧ old Y = F ∧ marks Y ∩ S = w ∩ S)).card =
        if ∀ i : Fin n, i ∉ holes → parity F i = wanted i
        then 2^(z - S.card - holes.card) else 0
  ) := by
  exact PEqualNP.Outside.L_lib_25646.main_proof
