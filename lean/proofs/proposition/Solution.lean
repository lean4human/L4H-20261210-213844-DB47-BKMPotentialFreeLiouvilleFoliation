import Mathlib
import Target

private abbrev DB47Phase := ℝ × ℝ × ℝ × ℝ
private abbrev DB47Level := ℝ × ℝ

private def db47w (p : DB47Phase) : ℝ := p.1
private def db47z (p : DB47Phase) : ℝ := p.2.1
private def db47p1 (p : DB47Phase) : ℝ := p.2.2.1
private def db47p2 (p : DB47Phase) : ℝ := p.2.2.2

private noncomputable def db47h0 (p : DB47Phase) : ℝ :=
  (2 * db47p1 p * db47p2 p + db47w p * (db47p2 p) ^ 2) / 2

private noncomputable def db47f0 (p : DB47Phase) : ℝ :=
  (-((db47p1 p) ^ 2) - 2 * db47w p * db47p1 p * db47p2 p +
    (db47z p - (db47w p) ^ 2) * (db47p2 p) ^ 2) / 2

private noncomputable def db47mom (p : DB47Phase) : DB47Level := (db47h0 p, db47f0 p)
private def db47disc (p : DB47Phase) : ℝ := (db47w p) ^ 2 - 4 * db47z p
private def db47zero (p : DB47Phase) : Prop := db47p1 p = 0 ∧ db47p2 p = 0

private noncomputable def db47Coord : DB47Phase ≃ₜ DB47Phase where
  toFun p := (p.1, p.2.1 - p.1 ^ 2 / 4, p.2.2.1 + p.1 * p.2.2.2 / 2, p.2.2.2)
  invFun q := (q.1, q.2.1 + q.1 ^ 2 / 4, q.2.2.1 - q.1 * q.2.2.2 / 2, q.2.2.2)
  left_inv p := by
    rcases p with ⟨w, z, p1, p2⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> dsimp <;> ring
  right_inv q := by
    rcases q with ⟨w, z, p1, p2⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma db47Coord_h0 (p : DB47Phase) :
    db47h0 p = (db47Coord p).2.2.1 * (db47Coord p).2.2.2 := by
  rcases p with ⟨w, z, p1, p2⟩
  dsimp [db47h0, db47Coord, db47w, db47z, db47p1, db47p2]
  ring

private lemma db47Coord_f0 (p : DB47Phase) :
    2 * db47f0 p =
      (db47Coord p).2.1 * (db47Coord p).2.2.2 ^ 2 -
        (db47Coord p).1 * db47h0 p - (db47Coord p).2.2.1 ^ 2 := by
  rcases p with ⟨w, z, p1, p2⟩
  dsimp [db47h0, db47f0, db47Coord, db47w, db47z, db47p1, db47p2]
  ring

private lemma db47Coord_disc (p : DB47Phase) :
    db47disc p = -4 * (db47Coord p).2.1 := by
  rcases p with ⟨w, z, p1, p2⟩
  dsimp [db47disc, db47Coord, db47w, db47z]
  ring

private lemma db47Coord_zero (p : DB47Phase) :
    db47zero p ↔ (db47Coord p).2.2.1 = 0 ∧ (db47Coord p).2.2.2 = 0 := by
  rcases p with ⟨w, z, p1, p2⟩
  dsimp [db47zero, db47Coord, db47p1, db47p2]
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, rfl⟩
    linarith

private lemma db47Coord_mom_symm (q : DB47Phase) :
    db47h0 (db47Coord.symm q) = q.2.2.1 * q.2.2.2 ∧
    db47f0 (db47Coord.symm q) = (q.2.1 * q.2.2.2 ^ 2 - q.1 * (q.2.2.1 * q.2.2.2) - q.2.2.1 ^ 2) / 2 := by
  rcases q with ⟨w, z, p1, p2⟩
  dsimp [db47h0, db47f0, db47Coord, db47w, db47z, db47p1, db47p2]
  constructor <;> ring

-- Part 2: Critical points via explicit HasFDerivAt
private def db47projW : DB47Phase →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
private def db47projZ : DB47Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
private def db47projP1 : DB47Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
private def db47projP2 : DB47Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private lemma db47_hasFDerivAt_w (p : DB47Phase) : HasFDerivAt db47w db47projW p :=
  db47projW.hasFDerivAt

private lemma db47_hasFDerivAt_z (p : DB47Phase) : HasFDerivAt db47z db47projZ p :=
  db47projZ.hasFDerivAt

private lemma db47_hasFDerivAt_p1 (p : DB47Phase) : HasFDerivAt db47p1 db47projP1 p :=
  db47projP1.hasFDerivAt

private lemma db47_hasFDerivAt_p2 (p : DB47Phase) : HasFDerivAt db47p2 db47projP2 p :=
  db47projP2.hasFDerivAt

private lemma db47_hasFDerivAt_h0 (p : DB47Phase) :
    HasFDerivAt db47h0
      (((db47p2 p ^ 2 / 2) • db47projW) +
        (db47p2 p • db47projP1) +
        ((db47p1 p + db47w p * db47p2 p) • db47projP2)) p := by
  have hw := db47_hasFDerivAt_w p
  have hp1 := db47_hasFDerivAt_p1 p
  have hp2 := db47_hasFDerivAt_p2 p
  have h1 : HasFDerivAt (fun x => (1 / 2 : ℝ) * (2 * db47p1 x * db47p2 x + db47w x * (db47p2 x) ^ 2)) _ p :=
    (((hp1.const_mul 2).mul hp2).add (hw.mul (hp2.pow 2))).const_mul (1 / 2 : ℝ)
  have hfun : (fun x => (1 / 2 : ℝ) * (2 * db47p1 x * db47p2 x + db47w x * (db47p2 x) ^ 2)) = db47h0 := by
    funext x; dsimp [db47h0]; ring
  rw [hfun] at h1
  convert h1 using 1
  apply ContinuousLinearMap.ext
  rintro ⟨dw, dz, dp1, dp2⟩
  simp [db47projW, db47projZ, db47projP1, db47projP2, db47w, db47z, db47p1, db47p2]
  ring

private lemma db47_hasFDerivAt_f0 (p : DB47Phase) :
    HasFDerivAt db47f0
      (((-db47p1 p * db47p2 p - db47w p * db47p2 p ^ 2) • db47projW) +
        ((db47p2 p ^ 2 / 2) • db47projZ) +
        ((-db47p1 p - db47w p * db47p2 p) • db47projP1) +
        ((-db47w p * db47p1 p + (db47z p - db47w p ^ 2) * db47p2 p) • db47projP2)) p := by
  have hw := db47_hasFDerivAt_w p
  have hz := db47_hasFDerivAt_z p
  have hp1 := db47_hasFDerivAt_p1 p
  have hp2 := db47_hasFDerivAt_p2 p
  have h1 : HasFDerivAt (fun x => (1 / 2 : ℝ) * (-((db47p1 x) ^ 2) - 2 * db47w x * db47p1 x * db47p2 x +
      (db47z x - (db47w x) ^ 2) * (db47p2 x) ^ 2)) _ p :=
    ((((hp1.pow 2).neg.sub (((hw.const_mul 2).mul hp1).mul hp2)).add
      ((hz.sub (hw.pow 2)).mul (hp2.pow 2))).const_mul (1 / 2 : ℝ))
  have hfun : (fun x => (1 / 2 : ℝ) * (-((db47p1 x) ^ 2) - 2 * db47w x * db47p1 x * db47p2 x +
      (db47z x - (db47w x) ^ 2) * (db47p2 x) ^ 2)) = db47f0 := by
    funext x; dsimp [db47f0]; ring
  rw [hfun] at h1
  convert h1 using 1
  apply ContinuousLinearMap.ext
  rintro ⟨dw, dz, dp1, dp2⟩
  simp [db47projW, db47projZ, db47projP1, db47projP2, db47w, db47z, db47p1, db47p2]
  ring

private lemma db47_crit (p : DB47Phase) :
    (∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • fderiv ℝ db47h0 p + b • fderiv ℝ db47f0 p = 0) ↔
      db47zero p := by
  rw [(db47_hasFDerivAt_h0 p).fderiv, (db47_hasFDerivAt_f0 p).fderiv]
  constructor
  · rintro ⟨a, b, hab, hlin⟩
    have hz := congrArg (fun L : DB47Phase →L[ℝ] ℝ => L (0, 1, 0, 0)) hlin
    have hp1 := congrArg (fun L : DB47Phase →L[ℝ] ℝ => L (0, 0, 1, 0)) hlin
    have hp2 := congrArg (fun L : DB47Phase →L[ℝ] ℝ => L (0, 0, 0, 1)) hlin
    simp [db47projW, db47projZ, db47projP1, db47projP2] at hz hp1 hp2
    by_cases h2 : db47p2 p = 0
    · rw [h2] at hp1 hp2
      have hbp1 : b * db47p1 p = 0 := by linarith
      have hap1 : a * db47p1 p = 0 := by
        have : a * db47p1 p - db47w p * (b * db47p1 p) = 0 := by linarith
        rw [hbp1] at this
        linarith
      have h1 : db47p1 p = 0 := by
        rcases hab with ha | hb
        · exact (mul_eq_zero.mp hap1).resolve_left ha
        · exact (mul_eq_zero.mp hbp1).resolve_left hb
      exact ⟨h1, h2⟩
    · have hb : b = 0 := hz.resolve_right h2
      rw [hb] at hp1
      have ha : a = 0 := by
        have : a * db47p2 p = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right h2
      rcases hab with h | h <;> contradiction
  · rintro ⟨h1, h2⟩
    refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    apply ContinuousLinearMap.ext
    rintro ⟨dw, dz, dp1, dp2⟩
    simp [db47projW, db47projZ, db47projP1, db47projP2, h1, h2]

-- Part 3: Fiber classification
private def db47Model (b : DB47Level) : Set DB47Phase :=
  {q | (b.1 ≠ 0 ∧ db47w q = 0 ∧ db47p1 q = 0 ∧ db47p2 q ≠ 0) ∨
    (b = (0, 0) ∧ db47p1 q = 0 ∧ (db47p2 q = 0 ∨ db47z q = 0)) ∨
    (b.1 = 0 ∧ db47p1 q = 0 ∧ db47p2 q ≠ 0 ∧
      ((0 < b.2 ∧ db47z q = 1) ∨ (b.2 < 0 ∧ db47z q = -1))) ∨
    (b.1 = 0 ∧ b.2 < 0 ∧ db47p2 q = 0 ∧ (db47p1 q = -1 ∨ db47p1 q = 1))}

private abbrev DB47Fiber (b : DB47Level) := {p : DB47Phase // db47mom p = b}

private lemma db47_fiber_eq {b : DB47Level} {p : DB47Phase} (hp : db47mom p = b) :
    (db47Coord p).2.2.1 * (db47Coord p).2.2.2 = b.1 ∧
    (db47Coord p).2.1 * (db47Coord p).2.2.2 ^ 2 - (db47Coord p).1 * b.1 -
      (db47Coord p).2.2.1 ^ 2 = 2 * b.2 := by
  have hh : db47h0 p = b.1 := congrArg Prod.fst hp
  have hf : db47f0 p = b.2 := congrArg Prod.snd hp
  refine ⟨by rw [← db47Coord_h0 p, hh], ?_⟩
  have := db47Coord_f0 p
  rw [hh, hf] at this
  linarith

private lemma db47_mom_of_coord {b : DB47Level} {q : DB47Phase}
    (h1 : q.2.2.1 * q.2.2.2 = b.1)
    (h2 : q.2.1 * q.2.2.2 ^ 2 - q.1 * b.1 - q.2.2.1 ^ 2 = 2 * b.2) :
    db47mom (db47Coord.symm q) = b := by
  rcases db47Coord_mom_symm q with ⟨hh, hf⟩
  apply Prod.ext
  · dsimp [db47mom]; rw [hh, h1]
  · dsimp [db47mom]; rw [hf, h1, h2]; ring

-- Case 1: b.1 ≠ 0
private noncomputable def db47FiberEquivNz (b : DB47Level) (hb : b.1 ≠ 0) :
    DB47Fiber b ≃ₜ ↥(db47Model b) where
  toFun p :=
    ⟨(0, (db47Coord p.val).2.1, 0, (db47Coord p.val).2.2.2), by
      have ⟨h1, _⟩ := db47_fiber_eq p.property
      have hp2 : (db47Coord p.val).2.2.2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact hb h1.symm
      exact Or.inl ⟨hb, rfl, rfl, hp2⟩⟩
  invFun q :=
    ⟨db47Coord.symm
      (((q.val.2.1 * q.val.2.2.2 ^ 2 - (b.1 / q.val.2.2.2) ^ 2 - 2 * b.2) / b.1),
        q.val.2.1, b.1 / q.val.2.2.2, q.val.2.2.2), by
      have hq : q.val.1 = 0 ∧ q.val.2.2.1 = 0 ∧ q.val.2.2.2 ≠ 0 := by
        rcases q.property with ⟨_, h1, h2, h3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · exact ⟨h1, h2, h3⟩
        · exfalso; exact hb (congrArg Prod.fst h0)
        · exfalso; exact hb h0
        · exfalso; exact hb h0
      have hp2 : q.val.2.2.2 ≠ 0 := hq.2.2
      apply db47_mom_of_coord
      · dsimp; field_simp [hp2]
      · dsimp; field_simp [hb, hp2]; ring⟩
  left_inv p := by
    apply Subtype.ext
    apply db47Coord.injective
    dsimp only
    rw [db47Coord.apply_symm_apply]
    have ⟨h1, h2⟩ := db47_fiber_eq p.property
    have hp2 : (db47Coord p.val).2.2.2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; exact hb h1.symm
    have hp1 : (db47Coord p.val).2.2.1 = b.1 / (db47Coord p.val).2.2.2 := by
      field_simp [hp2]; linarith
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
    · dsimp; rw [← hp1]; field_simp [hb]; linarith
    · dsimp; exact hp1.symm
  right_inv q := by
    apply Subtype.ext
    have hq : q.val.1 = 0 ∧ q.val.2.2.1 = 0 := by
      rcases q.property with ⟨_, h1, h2, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact ⟨h1, h2⟩
      · exfalso; exact hb (congrArg Prod.fst h0)
      · exfalso; exact hb h0
      · exfalso; exact hb h0
    rcases q with ⟨⟨w, z, p1, p2⟩, _⟩
    dsimp [db47w, db47p1] at hq
    dsimp only
    rw [db47Coord.apply_symm_apply]
    refine Prod.ext hq.1.symm (Prod.ext rfl (Prod.ext hq.2.symm rfl))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous (fun p : DB47Fiber b => db47Coord p.val) :=
      db47Coord.continuous.comp continuous_subtype_val
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hp2 : ∀ q : ↥(db47Model b), q.val.2.2.2 ≠ 0 := by
      intro q
      rcases q.property with ⟨_, _, _, h3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact h3
      · exfalso; exact hb (congrArg Prod.fst h0)
      · exfalso; exact hb h0
      · exfalso; exact hb h0
    apply db47Coord.symm.continuous.comp
    have hc1 : Continuous (fun q : ↥(db47Model b) => q.val.2.1) := by fun_prop
    have hc2 : Continuous (fun q : ↥(db47Model b) => q.val.2.2.2) := by fun_prop
    have hdiv : Continuous (fun q : ↥(db47Model b) => b.1 / q.val.2.2.2) :=
      continuous_const.div hc2 hp2
    exact Continuous.prodMk
      ((((hc1.mul (hc2.pow 2)).sub (hdiv.pow 2)).sub continuous_const).div_const b.1)
      (hc1.prodMk (hdiv.prodMk hc2))

-- Case 2: b = (0, 0)
private noncomputable def db47FiberEquivZero : DB47Fiber (0, 0) ≃ₜ ↥(db47Model (0, 0)) where
  toFun p :=
    ⟨db47Coord p.val, by
      have ⟨h1, h2⟩ := db47_fiber_eq p.property
      dsimp at h1 h2
      by_cases hp2 : (db47Coord p.val).2.2.2 = 0
      · rw [hp2] at h2
        have hp1 : (db47Coord p.val).2.2.1 = 0 := by nlinarith
        exact Or.inr (Or.inl ⟨rfl, hp1, Or.inl hp2⟩)
      · have hp1 : (db47Coord p.val).2.2.1 = 0 := (mul_eq_zero.mp h1).resolve_right hp2
        rw [hp1] at h2
        have hz : (db47Coord p.val).2.1 = 0 := by
          have hsq : (db47Coord p.val).2.2.2 ^ 2 ≠ 0 := pow_ne_zero 2 hp2
          have : (db47Coord p.val).2.1 * (db47Coord p.val).2.2.2 ^ 2 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hsq
        exact Or.inr (Or.inl ⟨rfl, hp1, Or.inr hz⟩)⟩
  invFun q :=
    ⟨db47Coord.symm q.val, by
      have hq : q.val.2.2.1 = 0 ∧ (q.val.2.2.2 = 0 ∨ q.val.2.1 = 0) := by
        rcases q.property with ⟨h0, _⟩ | ⟨_, h1, h2⟩ | ⟨_, _, _, h3 | h3⟩ | ⟨_, h0, _⟩
        · exfalso; exact h0 rfl
        · exact ⟨h1, h2⟩
        · exfalso; linarith [h3.1]
        · exfalso; linarith [h3.1]
        · exfalso; linarith
      apply db47_mom_of_coord
      · dsimp; rw [hq.1, zero_mul]
      · dsimp; rw [hq.1]; rcases hq.2 with h | h <;> rw [h] <;> ring⟩
  left_inv p := by apply Subtype.ext; exact db47Coord.symm_apply_apply p.val
  right_inv q := by apply Subtype.ext; exact db47Coord.apply_symm_apply q.val
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact db47Coord.continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact db47Coord.symm.continuous.comp continuous_subtype_val

-- Case 3: b.1 = 0 ∧ 0 < b.2
private noncomputable def db47FiberEquivPos (b : DB47Level) (hb1 : b.1 = 0) (hb2 : 0 < b.2) :
    DB47Fiber b ≃ₜ ↥(db47Model b) where
  toFun p :=
    ⟨((db47Coord p.val).1, 1, 0, (db47Coord p.val).2.2.2), by
      have ⟨h1, h2⟩ := db47_fiber_eq p.property
      rw [hb1] at h1 h2
      have hp2 : (db47Coord p.val).2.2.2 ≠ 0 := by
        intro h0; rw [h0] at h2; nlinarith
      exact Or.inr (Or.inr (Or.inl ⟨hb1, rfl, hp2, Or.inl ⟨hb2, rfl⟩⟩))⟩
  invFun q :=
    ⟨db47Coord.symm (q.val.1, 2 * b.2 / q.val.2.2.2 ^ 2, 0, q.val.2.2.2), by
      have hp2 : q.val.2.2.2 ≠ 0 := by
        rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, h0, _⟩
        · exfalso; exact h0 hb1
        · exfalso; rw [h0] at hb2; linarith
        · exact h3
        · exfalso; linarith
      apply db47_mom_of_coord
      · dsimp; rw [hb1]; ring
      · dsimp; rw [hb1]; field_simp [hp2]; ring⟩
  left_inv p := by
    apply Subtype.ext
    apply db47Coord.injective
    dsimp only
    rw [db47Coord.apply_symm_apply]
    have ⟨h1, h2⟩ := db47_fiber_eq p.property
    rw [hb1] at h1 h2
    have hp2 : (db47Coord p.val).2.2.2 ≠ 0 := by
      intro h0; rw [h0] at h2; nlinarith
    have hp1 : (db47Coord p.val).2.2.1 = 0 := (mul_eq_zero.mp h1).resolve_right hp2
    have hz : (db47Coord p.val).2.1 = 2 * b.2 / (db47Coord p.val).2.2.2 ^ 2 := by
      rw [hp1] at h2; field_simp [hp2]; linarith
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · dsimp; exact hz.symm
    · dsimp; exact hp1.symm
  right_inv q := by
    apply Subtype.ext
    have hq : q.val.2.1 = 1 ∧ q.val.2.2.1 = 0 := by
      rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1, _, ⟨_, h2⟩ | ⟨h0, _⟩⟩ | ⟨_, h0, _⟩
      · exfalso; exact h0 hb1
      · exfalso; rw [h0] at hb2; linarith
      · exact ⟨h2, h1⟩
      · exfalso; linarith
      · exfalso; linarith
    rcases q with ⟨⟨w, z, p1, p2⟩, _⟩
    dsimp [db47z, db47p1] at hq
    dsimp only
    rw [db47Coord.apply_symm_apply]
    refine Prod.ext rfl (Prod.ext hq.1.symm (Prod.ext hq.2.symm rfl))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous (fun p : DB47Fiber b => db47Coord p.val) :=
      db47Coord.continuous.comp continuous_subtype_val
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hp2 : ∀ q : ↥(db47Model b), q.val.2.2.2 ≠ 0 := by
      intro q
      rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, h0, _⟩
      · exfalso; exact h0 hb1
      · exfalso; rw [h0] at hb2; linarith
      · exact h3
      · exfalso; linarith
    apply db47Coord.symm.continuous.comp
    have hcw : Continuous (fun q : ↥(db47Model b) => q.val.1) := by fun_prop
    have hcp2 : Continuous (fun q : ↥(db47Model b) => q.val.2.2.2) := by fun_prop
    have hdiv : Continuous (fun q : ↥(db47Model b) => 2 * b.2 / q.val.2.2.2 ^ 2) :=
      continuous_const.div (hcp2.pow 2) (fun q => pow_ne_zero 2 (hp2 q))
    exact hcw.prodMk (hdiv.prodMk (continuous_const.prodMk hcp2))

-- Case 4: b.1 = 0 ∧ b.2 < 0
private noncomputable def db47FiberEquivNeg (b : DB47Level) (hb1 : b.1 = 0) (hb2 : b.2 < 0) :
    DB47Fiber b ≃ₜ ↥(db47Model b) where
  toFun p :=
    if h2 : (db47Coord p.val).2.2.2 = 0 then
      ⟨((db47Coord p.val).1, (db47Coord p.val).2.1,
        if 0 < (db47Coord p.val).2.2.1 then 1 else -1, 0), by
        right; right; right
        refine ⟨hb1, hb2, rfl, ?_⟩
        by_cases hpos : 0 < (db47Coord p.val).2.2.1 <;> simp [hpos, db47p1]⟩
    else
      ⟨((db47Coord p.val).1, -1, 0, (db47Coord p.val).2.2.2), by
        exact Or.inr (Or.inr (Or.inl ⟨hb1, rfl, by exact h2, Or.inr ⟨hb2, rfl⟩⟩))⟩
  invFun q :=
    if h2 : q.val.2.2.2 = 0 then
      ⟨db47Coord.symm (q.val.1, q.val.2.1, q.val.2.2.1 * Real.sqrt (-2 * b.2), 0), by
        have hp1 : q.val.2.2.1 = -1 ∨ q.val.2.2.1 = 1 := by
          rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hne, _⟩ | ⟨_, _, _, hpm⟩
          · exfalso; exact h0 hb1
          · exfalso; rw [h0] at hb2; linarith
          · exfalso; exact hne h2
          · exact hpm
        apply db47_mom_of_coord
        · dsimp; rw [hb1]; ring
        · dsimp; rw [hb1]
          have hsq : Real.sqrt (-2 * b.2) ^ 2 = -2 * b.2 := Real.sq_sqrt (by linarith)
          rcases hp1 with h | h <;> rw [h]
          · have : ((-1 : ℝ) * Real.sqrt (-2 * b.2)) ^ 2 = Real.sqrt (-2 * b.2) ^ 2 := by ring
            rw [this, hsq]; ring
          · have : ((1 : ℝ) * Real.sqrt (-2 * b.2)) ^ 2 = Real.sqrt (-2 * b.2) ^ 2 := by ring
            rw [this, hsq]; ring⟩
    else
      ⟨db47Coord.symm (q.val.1, 2 * b.2 / q.val.2.2.2 ^ 2, 0, q.val.2.2.2), by
        apply db47_mom_of_coord
        · dsimp; rw [hb1]; ring
        · dsimp; rw [hb1]; field_simp [h2]; ring⟩
  left_inv p := by
    apply Subtype.ext
    apply db47Coord.injective
    have ⟨h1, h2⟩ := db47_fiber_eq p.property
    rw [hb1] at h1 h2
    by_cases hp2 : (db47Coord p.val).2.2.2 = 0
    · dsimp only
      rw [dif_pos hp2]
      dsimp only
      rw [dif_pos rfl, db47Coord.apply_symm_apply]
      rw [hp2] at h2
      have hsq : (db47Coord p.val).2.2.1 ^ 2 = -2 * b.2 := by linarith
      have hr : Real.sqrt (-2 * b.2) ^ 2 = -2 * b.2 := Real.sq_sqrt (by linarith)
      have hpos_r : 0 < Real.sqrt (-2 * b.2) := Real.sqrt_pos.mpr (by linarith)
      have hval : (db47Coord p.val).2.2.1 = Real.sqrt (-2 * b.2) ∨
          (db47Coord p.val).2.2.1 = -Real.sqrt (-2 * b.2) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ hp2.symm))
      dsimp only
      rcases hval with h | h
      · rw [h, if_pos hpos_r]; ring
      · rw [h, if_neg (by linarith)]; ring
    · dsimp only
      rw [dif_neg hp2]
      dsimp only
      rw [dif_neg hp2, db47Coord.apply_symm_apply]
      have hp1 : (db47Coord p.val).2.2.1 = 0 := (mul_eq_zero.mp h1).resolve_right hp2
      have hz : (db47Coord p.val).2.1 = 2 * b.2 / (db47Coord p.val).2.2.2 ^ 2 := by
        rw [hp1] at h2; field_simp [hp2]; linarith
      refine Prod.ext rfl (Prod.ext hz.symm (Prod.ext hp1.symm rfl))
  right_inv q := by
    apply Subtype.ext
    by_cases hp2 : q.val.2.2.2 = 0
    · dsimp only
      rw [dif_pos hp2]
      have hp1 : q.val.2.2.1 = -1 ∨ q.val.2.2.1 = 1 := by
        rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hne, _⟩ | ⟨_, _, _, hpm⟩
        · exfalso; exact h0 hb1
        · exfalso; rw [h0] at hb2; linarith
        · exfalso; exact hne hp2
        · exact hpm
      have hpos_r : 0 < Real.sqrt (-2 * b.2) := Real.sqrt_pos.mpr (by linarith)
      have hc0 : (db47Coord (db47Coord.symm (q.val.1, q.val.2.1, q.val.2.2.1 * Real.sqrt (-2 * b.2), 0))).2.2.2 = 0 := by
        rw [db47Coord.apply_symm_apply]
      rw [dif_pos hc0]
      dsimp only
      rw [db47Coord.apply_symm_apply]
      rcases q with ⟨⟨w, z, p1, p2⟩, _⟩
      dsimp only at hp1 hp2 ⊢
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ hp2.symm))
      rcases hp1 with rfl | rfl
      · rw [if_neg (by linarith)]
      · rw [if_pos (by linarith)]
    · dsimp only
      rw [dif_neg hp2]
      have hq : q.val.2.1 = -1 ∧ q.val.2.2.1 = 0 := by
        rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1, _, ⟨h0, _⟩ | ⟨_, h2⟩⟩ | ⟨_, _, h0, _⟩
        · exfalso; exact h0 hb1
        · exfalso; rw [h0] at hb2; linarith
        · exfalso; linarith
        · exact ⟨h2, h1⟩
        · exfalso; exact hp2 h0
      have hcn : (db47Coord (db47Coord.symm (q.val.1, 2 * b.2 / q.val.2.2.2 ^ 2, 0, q.val.2.2.2))).2.2.2 ≠ 0 := by
        rw [db47Coord.apply_symm_apply]; exact hp2
      rw [dif_neg hcn]
      dsimp only
      rw [db47Coord.apply_symm_apply]
      rcases q with ⟨⟨w, z, p1, p2⟩, _⟩
      dsimp only [db47z, db47p1] at hq ⊢
      refine Prod.ext rfl (Prod.ext hq.1.symm (Prod.ext hq.2.symm rfl))
  continuous_toFun := by
    rw [continuous_induced_rng, continuous_iff_continuousAt]
    intro p
    have hc : Continuous (fun x : DB47Fiber b => db47Coord x.val) :=
      db47Coord.continuous.comp continuous_subtype_val
    by_cases hp2 : (db47Coord p.val).2.2.2 = 0
    · have ⟨_, h2⟩ := db47_fiber_eq p.property
      rw [hb1, hp2] at h2
      have hp1ne : (db47Coord p.val).2.2.1 ≠ 0 := by intro h0; rw [h0] at h2; nlinarith
      by_cases hpos : 0 < (db47Coord p.val).2.2.1
      · have hopen : IsOpen {x : DB47Fiber b | 0 < (db47Coord x.val).2.2.1} :=
          isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hc)))
        have hcont : Continuous (fun x : DB47Fiber b =>
            (((db47Coord x.val).1, (db47Coord x.val).2.1, (1 : ℝ), (0 : ℝ)) : DB47Phase)) := by fun_prop
        refine (hcont.continuousAt (x := p)).congr ?_
        filter_upwards [hopen.mem_nhds hpos] with x hx
        have hx1 : (db47Coord x.val).2.2.1 * (db47Coord x.val).2.2.2 = 0 := by
          have := (db47_fiber_eq x.property).1; rw [hb1] at this; exact this
        have hx2 : (db47Coord x.val).2.2.2 = 0 :=
          (mul_eq_zero.mp hx1).resolve_left (ne_of_gt hx)
        dsimp only [Function.comp_apply]
        simp [hx2, hx]
      · have hneg : (db47Coord p.val).2.2.1 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hp1ne
        have hopen : IsOpen {x : DB47Fiber b | (db47Coord x.val).2.2.1 < 0} :=
          isOpen_lt (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hc))) continuous_const
        have hcont : Continuous (fun x : DB47Fiber b =>
            (((db47Coord x.val).1, (db47Coord x.val).2.1, (-1 : ℝ), (0 : ℝ)) : DB47Phase)) := by fun_prop
        refine (hcont.continuousAt (x := p)).congr ?_
        filter_upwards [hopen.mem_nhds hneg] with x hx
        have hx1 : (db47Coord x.val).2.2.1 * (db47Coord x.val).2.2.2 = 0 := by
          have := (db47_fiber_eq x.property).1; rw [hb1] at this; exact this
        have hx2 : (db47Coord x.val).2.2.2 = 0 :=
          (mul_eq_zero.mp hx1).resolve_left (ne_of_lt hx)
        dsimp only [Function.comp_apply]
        simp [hx2, not_lt.mpr (le_of_lt hx)]
    · have hopen : IsOpen {x : DB47Fiber b | (db47Coord x.val).2.2.2 ≠ 0} :=
        isOpen_ne_fun (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hc))) continuous_const
      have hcont : Continuous (fun x : DB47Fiber b =>
          (((db47Coord x.val).1, (-1 : ℝ), (0 : ℝ), (db47Coord x.val).2.2.2) : DB47Phase)) := by fun_prop
      refine (hcont.continuousAt (x := p)).congr ?_
      filter_upwards [hopen.mem_nhds hp2] with x hx
      dsimp only [Function.comp_apply]
      simp [hx]
  continuous_invFun := by
    rw [continuous_induced_rng, continuous_iff_continuousAt]
    intro q
    by_cases hp2 : q.val.2.2.2 = 0
    · have hp1ne : q.val.2.2.1 ≠ 0 := by
        rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hne, _⟩ | ⟨_, _, _, h1 | h1⟩
        · exfalso; exact h0 hb1
        · exfalso; rw [h0] at hb2; linarith
        · exfalso; exact hne hp2
        · dsimp [db47p1] at h1; rw [h1]; norm_num
        · dsimp [db47p1] at h1; rw [h1]; norm_num
      have hopen : IsOpen {x : ↥(db47Model b) | x.val.2.2.1 ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      have hcont : Continuous (fun x : ↥(db47Model b) =>
          db47Coord.symm (x.val.1, x.val.2.1, x.val.2.2.1 * Real.sqrt (-2 * b.2), 0)) := by
        apply db47Coord.symm.continuous.comp; fun_prop
      refine (hcont.continuousAt (x := q)).congr ?_
      filter_upwards [hopen.mem_nhds hp1ne] with x hx
      have hx2 : x.val.2.2.2 = 0 := by
        rcases x.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, h2, _⟩
        · exfalso; exact h0 hb1
        · exfalso; rw [h0] at hb2; linarith
        · exfalso; exact hx h1
        · exact h2
      dsimp only [Function.comp_apply]
      simp [hx2]
    · have hopen : IsOpen {x : ↥(db47Model b) | x.val.2.2.2 ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      have hcont : ContinuousAt (fun x : ↥(db47Model b) =>
          db47Coord.symm (x.val.1, 2 * b.2 / x.val.2.2.2 ^ 2, 0, x.val.2.2.2)) q := by
        apply db47Coord.symm.continuous.continuousAt.comp
        have hcw : ContinuousAt (fun x : ↥(db47Model b) => x.val.1) q := by fun_prop
        have hcp2 : ContinuousAt (fun x : ↥(db47Model b) => x.val.2.2.2) q := by fun_prop
        have hdiv : ContinuousAt (fun x : ↥(db47Model b) => 2 * b.2 / x.val.2.2.2 ^ 2) q :=
          continuousAt_const.div (hcp2.pow 2) (pow_ne_zero 2 hp2)
        exact hcw.prodMk (hdiv.prodMk (continuousAt_const.prodMk hcp2))
      refine hcont.congr ?_
      filter_upwards [hopen.mem_nhds hp2] with x hx
      dsimp only [Function.comp_apply]
      simp [hx]

private lemma db47_fiber_class (b : DB47Level) :
    ∃ e : DB47Fiber b ≃ₜ ↥(db47Model b), ∀ p : DB47Fiber b,
      (0 ≤ db47disc p.val ↔ db47z (e p).val ≤ 0) ∧
      (db47disc p.val = 0 ↔ db47z (e p).val = 0) ∧
      (db47zero p.val ↔ b = (0, 0) ∧ db47p2 (e p).val = 0) := by
  by_cases hb1 : b.1 ≠ 0
  · refine ⟨db47FiberEquivNz b hb1, fun p => ?_⟩
    have hdisc := db47Coord_disc p.val
    have ⟨h1, _⟩ := db47_fiber_eq p.property
    have hp2 : (db47Coord p.val).2.2.2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; exact hb1 h1.symm
    refine ⟨?_, ?_, ?_⟩
    · dsimp [db47FiberEquivNz, db47z]; rw [hdisc]; constructor <;> intro h <;> linarith
    · dsimp [db47FiberEquivNz, db47z]; rw [hdisc]; constructor <;> intro h <;> linarith
    · rw [db47Coord_zero]; dsimp [db47FiberEquivNz, db47p2]
      exact ⟨fun h => absurd h.2 hp2, fun h => absurd (congrArg Prod.fst h.1) hb1⟩
  · push Not at hb1
    rcases lt_trichotomy b.2 0 with hb2 | hb2 | hb2
    · refine ⟨db47FiberEquivNeg b hb1 hb2, fun p => ?_⟩
      have hdisc := db47Coord_disc p.val
      have ⟨h1, h2⟩ := db47_fiber_eq p.property
      rw [hb1] at h1 h2
      have hne0 : b ≠ (0, 0) := fun h => by rw [h] at hb2; linarith
      have hnz : ¬ db47zero p.val := by
        rw [db47Coord_zero]; rintro ⟨hz1, hz2⟩; rw [hz1, hz2] at h2; linarith
      by_cases hp2 : (db47Coord p.val).2.2.2 = 0
      · refine ⟨?_, ?_, ?_⟩
        · dsimp [db47FiberEquivNeg, db47z]; simp only [hp2, dite_true]; rw [hdisc]; constructor <;> intro h <;> linarith
        · dsimp [db47FiberEquivNeg, db47z]; simp only [hp2, dite_true]; rw [hdisc]; constructor <;> intro h <;> linarith
        · exact ⟨fun h => absurd h hnz, fun h => absurd h.1 hne0⟩
      · have hp1 : (db47Coord p.val).2.2.1 = 0 := (mul_eq_zero.mp h1).resolve_right hp2
        have hzneg : (db47Coord p.val).2.1 < 0 := by
          rw [hp1] at h2
          have hsq : 0 < (db47Coord p.val).2.2.2 ^ 2 := sq_pos_of_ne_zero hp2
          nlinarith
        refine ⟨?_, ?_, ?_⟩
        · dsimp [db47FiberEquivNeg, db47z]; simp only [hp2, dite_false]; rw [hdisc]; constructor <;> intro _ <;> linarith
        · dsimp [db47FiberEquivNeg, db47z]; simp only [hp2, dite_false]; rw [hdisc]; constructor <;> intro h <;> linarith
        · exact ⟨fun h => absurd h hnz, fun h => absurd h.1 hne0⟩
    · have hb0 : b = (0, 0) := Prod.ext hb1 hb2
      subst hb0
      refine ⟨db47FiberEquivZero, fun p => ?_⟩
      have hdisc := db47Coord_disc p.val
      have ⟨h1, h2⟩ := db47_fiber_eq p.property
      dsimp at h1 h2
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ db47disc p.val ↔ (db47Coord p.val).2.1 ≤ 0
        rw [hdisc]; constructor <;> intro h <;> linarith
      · change db47disc p.val = 0 ↔ (db47Coord p.val).2.1 = 0
        rw [hdisc]; constructor <;> intro h <;> linarith
      · rw [db47Coord_zero]
        change (db47Coord p.val).2.2.1 = 0 ∧ (db47Coord p.val).2.2.2 = 0 ↔
          (0, 0) = ((0, 0) : DB47Level) ∧ (db47Coord p.val).2.2.2 = 0
        constructor
        · rintro ⟨_, h⟩; exact ⟨rfl, h⟩
        · rintro ⟨_, h⟩; rw [h] at h2; exact ⟨by nlinarith, h⟩
    · refine ⟨db47FiberEquivPos b hb1 hb2, fun p => ?_⟩
      have hdisc := db47Coord_disc p.val
      have ⟨h1, h2⟩ := db47_fiber_eq p.property
      rw [hb1] at h1 h2
      have hp2 : (db47Coord p.val).2.2.2 ≠ 0 := by intro h0; rw [h0] at h2; nlinarith
      have hp1 : (db47Coord p.val).2.2.1 = 0 := (mul_eq_zero.mp h1).resolve_right hp2
      have hzpos : 0 < (db47Coord p.val).2.1 := by
        rw [hp1] at h2
        have hsq : 0 < (db47Coord p.val).2.2.2 ^ 2 := sq_pos_of_ne_zero hp2
        nlinarith
      have hne0 : b ≠ (0, 0) := fun h => by rw [h] at hb2; linarith
      refine ⟨?_, ?_, ?_⟩
      · dsimp [db47FiberEquivPos, db47z]; rw [hdisc]; constructor <;> intro h <;> linarith
      · dsimp [db47FiberEquivPos, db47z]; rw [hdisc]; constructor <;> intro h <;> linarith
      · rw [db47Coord_zero]
        exact ⟨fun h => absurd h.2 hp2, fun h => absurd h.1 hne0⟩

-- Part 4 & 5: Local product triviality
private def db47LocalProduct (preserveRegions : Bool) (b : DB47Level) : Prop :=
  ∃ U : Set DB47Level, IsOpen U ∧ b ∈ U ∧
    ∃ e : {p : DB47Phase // db47mom p ∈ U} ≃ₜ ({c : DB47Level // c ∈ U} × DB47Fiber b),
      ∀ p : {p : DB47Phase // db47mom p ∈ U},
        (e p).1.val = db47mom p.val ∧
          (preserveRegions = true →
            ((0 ≤ db47disc p.val ↔ 0 ≤ db47disc (e p).2.val) ∧
              (db47disc p.val = 0 ↔ db47disc (e p).2.val = 0)))

private lemma db47_localProduct_nz (preserveRegions : Bool) (b : DB47Level) (hb : b.1 ≠ 0) :
    db47LocalProduct preserveRegions b := by
  let U : Set DB47Level := {c | c.1 ≠ 0}
  refine ⟨U, isOpen_ne_fun continuous_fst continuous_const, hb, ?_⟩
  let e : {p : DB47Phase // db47mom p ∈ U} ≃ₜ ({c : DB47Level // c ∈ U} × DB47Fiber b) :=
    { toFun := fun p =>
        let q := db47Coord p.val
        (⟨db47mom p.val, p.property⟩,
         ⟨db47Coord.symm
            (((q.2.1 * q.2.2.2 ^ 2 - (b.1 / q.2.2.2) ^ 2 - 2 * b.2) / b.1),
              q.2.1, b.1 / q.2.2.2, q.2.2.2), by
            have ⟨h1, _⟩ := db47_fiber_eq (b := db47mom p.val) rfl
            have hp2 : q.2.2.2 ≠ 0 := by
              intro h0; rw [h0, mul_zero] at h1; exact p.property h1.symm
            apply db47_mom_of_coord
            · dsimp; field_simp [hp2]
            · dsimp; field_simp [hb, hp2]; ring⟩)
      invFun := fun cr =>
        let c := cr.1.val
        let q := db47Coord cr.2.val
        ⟨db47Coord.symm
          (((q.2.1 * q.2.2.2 ^ 2 - (c.1 / q.2.2.2) ^ 2 - 2 * c.2) / c.1),
            q.2.1, c.1 / q.2.2.2, q.2.2.2), by
          have ⟨h1, _⟩ := db47_fiber_eq cr.2.property
          have hp2 : q.2.2.2 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at h1; exact hb h1.symm
          have hmom : db47mom (db47Coord.symm
              (((q.2.1 * q.2.2.2 ^ 2 - (c.1 / q.2.2.2) ^ 2 - 2 * c.2) / c.1),
                q.2.1, c.1 / q.2.2.2, q.2.2.2)) = c := by
            apply db47_mom_of_coord
            · dsimp; field_simp [hp2]
            · dsimp; have hc1 : c.1 ≠ 0 := cr.1.property; field_simp [hc1, hp2]; ring
          rw [hmom]; exact cr.1.property⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply db47Coord.injective
        dsimp only
        rw [db47Coord.apply_symm_apply, db47Coord.apply_symm_apply]
        have ⟨h1, h2⟩ := db47_fiber_eq (b := db47mom p.val) rfl
        have hc1 : (db47mom p.val).1 ≠ 0 := p.property
        have hp2 : (db47Coord p.val).2.2.2 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h1; exact hc1 h1.symm
        have hp1 : (db47Coord p.val).2.2.1 = (db47mom p.val).1 / (db47Coord p.val).2.2.2 := by
          field_simp [hp2]; linarith
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
        · dsimp; rw [← hp1]; field_simp [hc1]; linarith
        · dsimp; exact hp1.symm
      right_inv := fun ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext; dsimp only
          have ⟨h1, _⟩ := db47_fiber_eq hr
          have hp2 : (db47Coord r).2.2.2 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at h1; exact hb h1.symm
          apply db47_mom_of_coord
          · dsimp; field_simp [hp2]
          · dsimp; have hc1 : c.1 ≠ 0 := hc; field_simp [hc1, hp2]; ring
        · apply Subtype.ext; apply db47Coord.injective
          dsimp only
          rw [db47Coord.apply_symm_apply, db47Coord.apply_symm_apply]
          have ⟨h1, h2⟩ := db47_fiber_eq hr
          have hp2 : (db47Coord r).2.2.2 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at h1; exact hb h1.symm
          have hp1 : (db47Coord r).2.2.1 = b.1 / (db47Coord r).2.2.2 := by
            field_simp [hp2]; linarith
          refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
          · dsimp; rw [← hp1]; field_simp [hb]; linarith
          · dsimp; exact hp1.symm
      continuous_toFun := by
        have hcm : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => db47mom p.val) := by
          dsimp [db47mom, db47h0, db47f0, db47w, db47z, db47p1, db47p2]; fun_prop
        have hcq : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => db47Coord p.val) :=
          db47Coord.continuous.comp continuous_subtype_val
        have hp2 : ∀ p : {p : DB47Phase // db47mom p ∈ U}, (db47Coord p.val).2.2.2 ≠ 0 := by
          intro p h0
          have ⟨h1, _⟩ := db47_fiber_eq (b := db47mom p.val) rfl
          rw [h0, mul_zero] at h1; exact p.property h1.symm
        refine Continuous.prodMk (hcm.subtype_mk _) (Continuous.subtype_mk ?_ _)
        apply db47Coord.symm.continuous.comp
        have hc1 : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => (db47Coord p.val).2.1) := by fun_prop
        have hc2 : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => (db47Coord p.val).2.2.2) := by fun_prop
        have hdiv : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => b.1 / (db47Coord p.val).2.2.2) :=
          continuous_const.div hc2 hp2
        exact ((((hc1.mul (hc2.pow 2)).sub (hdiv.pow 2)).sub continuous_const).div_const b.1).prodMk
          (hc1.prodMk (hdiv.prodMk hc2))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        apply db47Coord.symm.continuous.comp
        have hcc1 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => cr.1.val.1) := by fun_prop
        have hcc2 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => cr.1.val.2) := by fun_prop
        have hcq : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => db47Coord cr.2.val) :=
          db47Coord.continuous.comp (continuous_subtype_val.comp continuous_snd)
        have hc1 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => (db47Coord cr.2.val).2.1) := by fun_prop
        have hc2 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => (db47Coord cr.2.val).2.2.2) := by fun_prop
        have hp2 : ∀ cr : {c : DB47Level // c ∈ U} × DB47Fiber b, (db47Coord cr.2.val).2.2.2 ≠ 0 := by
          intro cr h0
          have ⟨h1, _⟩ := db47_fiber_eq cr.2.property
          rw [h0, mul_zero] at h1; exact hb h1.symm
        have hdiv1 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => cr.1.val.1 / (db47Coord cr.2.val).2.2.2) :=
          hcc1.div hc2 hp2
        have hdiv0 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b =>
            ((db47Coord cr.2.val).2.1 * (db47Coord cr.2.val).2.2.2 ^ 2 -
              (cr.1.val.1 / (db47Coord cr.2.val).2.2.2) ^ 2 - 2 * cr.1.val.2) / cr.1.val.1) :=
          (((hc1.mul (hc2.pow 2)).sub (hdiv1.pow 2)).sub (continuous_const.mul hcc2)).div hcc1 (fun cr => cr.1.property)
        exact hdiv0.prodMk (hc1.prodMk (hdiv1.prodMk hc2)) }
  refine ⟨e, fun p => ⟨rfl, fun _ => ?_⟩⟩
  rw [db47Coord_disc p.val, db47Coord_disc (e p).2.val]
  dsimp [e]
  rw [db47Coord.apply_symm_apply]
  exact ⟨Iff.rfl, Iff.rfl⟩

private lemma db47_localProduct_pos (b : DB47Level) (hb1 : b.1 = 0) (hb2 : 0 < b.2) :
    db47LocalProduct false b := by
  let U : Set DB47Level := {c | 0 < c.2}
  refine ⟨U, isOpen_lt continuous_const continuous_snd, hb2, ?_⟩
  let e : {p : DB47Phase // db47mom p ∈ U} ≃ₜ ({c : DB47Level // c ∈ U} × DB47Fiber b) :=
    { toFun := fun p =>
        let q := db47Coord p.val
        (⟨db47mom p.val, p.property⟩,
         ⟨db47Coord.symm (q.1, 2 * b.2 / q.2.2.2 ^ 2, 0, q.2.2.2), by
            have ⟨h1, h2⟩ := db47_fiber_eq (b := db47mom p.val) rfl
            have hp2 : q.2.2.2 ≠ 0 := by
              intro h0
              have hc1 : (db47mom p.val).1 = 0 := by rw [← h1, h0, mul_zero]
              rw [h0, hc1] at h2
              have : 0 < (db47mom p.val).2 := p.property
              nlinarith
            apply db47_mom_of_coord
            · dsimp; rw [hb1]; ring
            · dsimp; rw [hb1]; field_simp [hp2]; ring⟩)
      invFun := fun cr =>
        let c := cr.1.val
        let q := db47Coord cr.2.val
        ⟨db47Coord.symm
          (q.1, (2 * c.2 + q.1 * c.1 + (c.1 / q.2.2.2) ^ 2) / q.2.2.2 ^ 2,
            c.1 / q.2.2.2, q.2.2.2), by
          have ⟨h1, h2⟩ := db47_fiber_eq cr.2.property
          rw [hb1] at h1 h2
          have hp2 : q.2.2.2 ≠ 0 := by intro h0; rw [h0] at h2; nlinarith
          have hmom : db47mom (db47Coord.symm
              (q.1, (2 * c.2 + q.1 * c.1 + (c.1 / q.2.2.2) ^ 2) / q.2.2.2 ^ 2,
                c.1 / q.2.2.2, q.2.2.2)) = c := by
            apply db47_mom_of_coord
            · dsimp; field_simp [hp2]
            · dsimp; field_simp [hp2]; ring
          rw [hmom]; exact cr.1.property⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply db47Coord.injective
        dsimp only
        rw [db47Coord.apply_symm_apply, db47Coord.apply_symm_apply]
        have ⟨h1, h2⟩ := db47_fiber_eq (b := db47mom p.val) rfl
        have hp2 : (db47Coord p.val).2.2.2 ≠ 0 := by
          intro h0
          have hc1 : (db47mom p.val).1 = 0 := by rw [← h1, h0, mul_zero]
          rw [h0, hc1] at h2
          have : 0 < (db47mom p.val).2 := p.property
          nlinarith
        have hp1 : (db47Coord p.val).2.2.1 = (db47mom p.val).1 / (db47Coord p.val).2.2.2 := by
          field_simp [hp2]; linarith
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
        · dsimp; rw [← hp1]; field_simp [hp2]; linarith
        · dsimp; exact hp1.symm
      right_inv := fun ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ => by
        have ⟨h1, h2⟩ := db47_fiber_eq hr
        rw [hb1] at h1 h2
        have hp2 : (db47Coord r).2.2.2 ≠ 0 := by intro h0; rw [h0] at h2; nlinarith
        have hp1 : (db47Coord r).2.2.1 = 0 := (mul_eq_zero.mp h1).resolve_right hp2
        apply Prod.ext
        · apply Subtype.ext; dsimp only
          apply db47_mom_of_coord
          · dsimp; field_simp [hp2]
          · dsimp; field_simp [hp2]; ring
        · apply Subtype.ext; apply db47Coord.injective
          dsimp only
          rw [db47Coord.apply_symm_apply, db47Coord.apply_symm_apply]
          refine Prod.ext rfl (Prod.ext ?_ (Prod.ext hp1.symm rfl))
          dsimp; rw [hp1] at h2; field_simp [hp2]; linarith
      continuous_toFun := by
        have hcm : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => db47mom p.val) := by
          dsimp [db47mom, db47h0, db47f0, db47w, db47z, db47p1, db47p2]; fun_prop
        have hcq : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => db47Coord p.val) :=
          db47Coord.continuous.comp continuous_subtype_val
        have hp2 : ∀ p : {p : DB47Phase // db47mom p ∈ U}, (db47Coord p.val).2.2.2 ≠ 0 := by
          intro p h0
          have ⟨h1, h2⟩ := db47_fiber_eq (b := db47mom p.val) rfl
          have hc1 : (db47mom p.val).1 = 0 := by rw [← h1, h0, mul_zero]
          rw [h0, hc1] at h2
          have : 0 < (db47mom p.val).2 := p.property
          nlinarith
        refine Continuous.prodMk (hcm.subtype_mk _) (Continuous.subtype_mk ?_ _)
        apply db47Coord.symm.continuous.comp
        have hcw : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => (db47Coord p.val).1) := by fun_prop
        have hcp2 : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => (db47Coord p.val).2.2.2) := by fun_prop
        have hdiv : Continuous (fun p : {p : DB47Phase // db47mom p ∈ U} => 2 * b.2 / (db47Coord p.val).2.2.2 ^ 2) :=
          continuous_const.div (hcp2.pow 2) (fun p => pow_ne_zero 2 (hp2 p))
        exact hcw.prodMk (hdiv.prodMk (continuous_const.prodMk hcp2))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        apply db47Coord.symm.continuous.comp
        have hcc1 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => cr.1.val.1) := by fun_prop
        have hcc2 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => cr.1.val.2) := by fun_prop
        have hcq : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => db47Coord cr.2.val) :=
          db47Coord.continuous.comp (continuous_subtype_val.comp continuous_snd)
        have hcw : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => (db47Coord cr.2.val).1) := by fun_prop
        have hcp2 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => (db47Coord cr.2.val).2.2.2) := by fun_prop
        have hp2 : ∀ cr : {c : DB47Level // c ∈ U} × DB47Fiber b, (db47Coord cr.2.val).2.2.2 ≠ 0 := by
          intro cr h0
          have ⟨_, h2⟩ := db47_fiber_eq cr.2.property
          rw [hb1, h0] at h2; nlinarith
        have hdiv1 : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b => cr.1.val.1 / (db47Coord cr.2.val).2.2.2) :=
          hcc1.div hcp2 hp2
        have hdivz : Continuous (fun cr : {c : DB47Level // c ∈ U} × DB47Fiber b =>
            (2 * cr.1.val.2 + (db47Coord cr.2.val).1 * cr.1.val.1 +
              (cr.1.val.1 / (db47Coord cr.2.val).2.2.2) ^ 2) / (db47Coord cr.2.val).2.2.2 ^ 2) :=
          (((continuous_const.mul hcc2).add (hcw.mul hcc1)).add (hdiv1.pow 2)).div
            (hcp2.pow 2) (fun cr => pow_ne_zero 2 (hp2 cr))
        exact hcw.prodMk (hdivz.prodMk (hdiv1.prodMk hcp2)) }
  exact ⟨e, fun _ => ⟨rfl, fun h => Bool.noConfusion h⟩⟩

-- Fiber homeomorphism extracted from a localProduct
private def db47_fiberHomeo_of_local {b c : DB47Level}
    {U : Set DB47Level} (hc : c ∈ U)
    (e : {p : DB47Phase // db47mom p ∈ U} ≃ₜ ({d : DB47Level // d ∈ U} × DB47Fiber b))
    (he : ∀ p : {p : DB47Phase // db47mom p ∈ U}, (e p).1.val = db47mom p.val) :
    DB47Fiber c ≃ₜ DB47Fiber b where
  toFun p := (e ⟨p.val, by rw [p.property]; exact hc⟩).2
  invFun r :=
    ⟨(e.symm (⟨c, hc⟩, r)).val, by
      have h := he (e.symm (⟨c, hc⟩, r))
      rw [e.apply_symm_apply] at h
      exact h.symm⟩
  left_inv p := by
    apply Subtype.ext
    have hpU : db47mom p.val ∈ U := by rw [p.property]; exact hc
    have h1 : (e ⟨p.val, hpU⟩).1 = ⟨c, hc⟩ :=
      Subtype.ext (by rw [he]; exact p.property)
    have h2 : (⟨c, hc⟩, (e ⟨p.val, hpU⟩).2) = e ⟨p.val, hpU⟩ := by
      apply Prod.ext
      · exact h1.symm
      · rfl
    change (e.symm (⟨c, hc⟩, (e ⟨p.val, hpU⟩).2)).val = p.val
    rw [h2, e.symm_apply_apply]
  right_inv r := by
    have h : e (e.symm (⟨c, hc⟩, r)) = (⟨c, hc⟩, r) := e.apply_symm_apply (⟨c, hc⟩, r)
    exact congrArg Prod.snd h
  continuous_toFun :=
    continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  continuous_invFun :=
    (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _

-- Pick ε > 0 with (ε, b.2) ∈ U for open U ∋ (0, b.2)
private lemma db47_exists_eps {b : DB47Level} {U : Set DB47Level}
    (hU : IsOpen U) (hbU : b ∈ U) (hb1 : b.1 = 0) :
    ∃ ε : ℝ, 0 < ε ∧ (ε, b.2) ∈ U := by
  have hcont : Continuous (fun t : ℝ => (t, b.2)) := continuous_id.prodMk continuous_const
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => (t, b.2)) ⁻¹' U := by
    show (0, b.2) ∈ U; rw [← hb1]; exact hbU
  have hnhds : (fun t : ℝ => (t, b.2)) ⁻¹' U ∈ nhds (0 : ℝ) :=
    (hU.preimage hcont).mem_nhds h0
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
  linarith

-- Helper: model (0, 0) is path-connected hence connected
private lemma db47_connected_zero : ConnectedSpace (DB47Fiber (0, 0)) := by
  have hm : ConnectedSpace ↥(db47Model (0, 0)) := by
    let origin : ↥(db47Model (0, 0)) := ⟨(0, 0, 0, 0), Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)⟩
    have hjoin : ∀ x : ↥(db47Model (0, 0)), Joined origin x := by
      intro x
      have hx : x.val.2.2.1 = 0 ∧ (x.val.2.2.2 = 0 ∨ x.val.2.1 = 0) := by
        rcases x.property with ⟨h0, _⟩ | ⟨_, h1, h2⟩ | ⟨_, _, _, h3 | h3⟩ | ⟨_, h0, _⟩
        · exfalso; exact h0 rfl
        · exact ⟨h1, h2⟩
        · exfalso; linarith [h3.1]
        · exfalso; linarith [h3.1]
        · exfalso; linarith
      refine ⟨{
        toFun := fun t =>
          ⟨((t : ℝ) * x.val.1, (t : ℝ) * x.val.2.1, 0, (t : ℝ) * x.val.2.2.2), by
            right; left; refine ⟨rfl, rfl, ?_⟩
            rcases hx.2 with h | h
            · left; dsimp [db47p2]; rw [h, mul_zero]
            · right; dsimp [db47z]; rw [h, mul_zero]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _; fun_prop
        source' := by apply Subtype.ext; simp [origin]
        target' := by
          apply Subtype.ext
          rcases x with ⟨⟨w, z, p1, p2⟩, _⟩
          dsimp at hx
          simp [hx.1] }⟩
    exact @PathConnectedSpace.connectedSpace _ _ ⟨⟨origin⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩
  exact db47FiberEquivZero.symm.surjective.connectedSpace db47FiberEquivZero.symm.continuous

-- Failure of localProduct false at (0, 0)
private lemma db47_not_localProduct_zero : ¬ db47LocalProduct false (0, 0) := by
  rintro ⟨U, hU, hbU, e, he⟩
  rcases db47_exists_eps hU hbU rfl with ⟨ε, hε, hεU⟩
  have hhomeo : DB47Fiber (ε, 0) ≃ₜ DB47Fiber (0, 0) :=
    db47_fiberHomeo_of_local hεU e (fun p => (he p).1)
  haveI : ConnectedSpace (DB47Fiber (0, 0)) := db47_connected_zero
  haveI : ConnectedSpace (DB47Fiber (ε, 0)) :=
    hhomeo.symm.surjective.connectedSpace hhomeo.symm.continuous
  haveI : ConnectedSpace ↥(db47Model (ε, 0)) :=
    (db47FiberEquivNz (ε, 0) (ne_of_gt hε)).surjective.connectedSpace
      (db47FiberEquivNz (ε, 0) (ne_of_gt hε)).continuous
  let f : ↥(db47Model (ε, 0)) → Bool := fun q => decide (0 < q.val.2.2.2)
  have hf : Continuous f := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have : f ⁻¹' {false} = {q : ↥(db47Model (ε, 0)) | q.val.2.2.2 < 0} := by
        ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, f,
          decide_eq_false_iff_not, not_lt]
        have hp2 : q.val.2.2.2 ≠ 0 := by
          rcases q.property with ⟨_, _, _, h3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · exact h3
          · exfalso; have := congrArg Prod.fst h0; dsimp at this; linarith
          · exfalso; dsimp at h0; linarith
          · exfalso; dsimp at h0; linarith
        exact ⟨fun h => lt_of_le_of_ne h hp2, le_of_lt⟩
      rw [this]
      exact isOpen_lt (by fun_prop) continuous_const
    · have : f ⁻¹' {true} = {q : ↥(db47Model (ε, 0)) | 0 < q.val.2.2.2} := by
        ext q; simp [f]
      rw [this]
      exact isOpen_lt continuous_const (by fun_prop)
  have hconst : ∀ x y : ↥(db47Model (ε, 0)), f x = f y := fun x y =>
    IsPreconnected.subsingleton (isPreconnected_univ.image f hf.continuousOn)
      ⟨x, Set.mem_univ _, rfl⟩ ⟨y, Set.mem_univ _, rfl⟩
  let qpos : ↥(db47Model (ε, 0)) := ⟨(0, 0, 0, 1), Or.inl ⟨ne_of_gt hε, rfl, rfl, one_ne_zero⟩⟩
  let qneg : ↥(db47Model (ε, 0)) := ⟨(0, 0, 0, -1), Or.inl ⟨ne_of_gt hε, rfl, rfl, by norm_num [db47p2]⟩⟩
  have h := hconst qpos qneg
  simp [f, qpos, qneg] at h
  linarith

-- Failure of localProduct false at (0, b2) with b2 < 0
private lemma db47_not_localProduct_neg (b : DB47Level) (hb1 : b.1 = 0) (hb2 : b.2 < 0) :
    ¬ db47LocalProduct false b := by
  rintro ⟨U, hU, hbU, e, he⟩
  rcases db47_exists_eps hU hbU hb1 with ⟨ε, hε, hεU⟩
  have hhomeo : DB47Fiber (ε, b.2) ≃ₜ DB47Fiber b :=
    db47_fiberHomeo_of_local hεU e (fun p => (he p).1)
  let hmod : ↥(db47Model (ε, b.2)) ≃ₜ ↥(db47Model b) :=
    (db47FiberEquivNz (ε, b.2) (ne_of_gt hε)).symm.trans (hhomeo.trans (db47FiberEquivNeg b hb1 hb2))
  let g : ↥(db47Model b) → Fin 3 := fun q =>
    if q.val.2.2.2 = 0 then (if 0 < q.val.2.2.1 then 0 else 1) else 2
  have hg : Continuous g := by
    rw [continuous_discrete_rng]
    intro i
    fin_cases i
    · change IsOpen (g ⁻¹' {(0 : Fin 3)})
      have : g ⁻¹' {(0 : Fin 3)} = {q : ↥(db47Model b) | 0 < q.val.2.2.1} := by
        ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, g]
        rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1, hne, _⟩ | ⟨_, _, h2, h1 | h1⟩
        · exfalso; exact h0 hb1
        · exfalso; rw [h0] at hb2; linarith
        · dsimp [db47p1, db47p2] at h1 hne; simp [hne, h1]
        · dsimp [db47p1, db47p2] at h1 h2; simp [h2, h1]
        · dsimp [db47p1, db47p2] at h1 h2; simp [h2, h1]
      rw [this]; exact isOpen_lt continuous_const (by fun_prop)
    · change IsOpen (g ⁻¹' {(1 : Fin 3)})
      have : g ⁻¹' {(1 : Fin 3)} = {q : ↥(db47Model b) | q.val.2.2.1 < 0} := by
        ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, g]
        rcases q.property with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1, hne, _⟩ | ⟨_, _, h2, h1 | h1⟩
        · exfalso; exact h0 hb1
        · exfalso; rw [h0] at hb2; linarith
        · dsimp [db47p1, db47p2] at h1 hne; simp [hne, h1]
        · dsimp [db47p1, db47p2] at h1 h2; simp [h2, h1]
        · dsimp [db47p1, db47p2] at h1 h2; simp [h2, h1]
      rw [this]; exact isOpen_lt (by fun_prop) continuous_const
    · change IsOpen (g ⁻¹' {(2 : Fin 3)})
      have : g ⁻¹' {(2 : Fin 3)} = {q : ↥(db47Model b) | q.val.2.2.2 ≠ 0} := by
        ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, g]
        by_cases h2 : q.val.2.2.2 = 0
        · simp only [h2, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
          split_ifs <;> decide
        · simp [h2]
      rw [this]; exact isOpen_ne_fun (by fun_prop) continuous_const
  let F : ↥(db47Model (ε, b.2)) → Fin 3 := g ∘ hmod
  have hF : Continuous F := hg.comp hmod.continuous
  let Spos : Set ↥(db47Model (ε, b.2)) := {q | 0 < q.val.2.2.2}
  let Sneg : Set ↥(db47Model (ε, b.2)) := {q | q.val.2.2.2 < 0}
  have hSpos : IsPreconnected Spos := by
    have hpre : IsPreconnected (Set.univ : Set (ℝ × Set.Ioi (0 : ℝ))) := by
      haveI : ConnectedSpace (Set.Ioi (0 : ℝ)) :=
        Subtype.connectedSpace ⟨⟨1, by norm_num⟩, isPreconnected_Ioi⟩
      exact isPreconnected_univ
    have himg : Spos = (fun p : ℝ × Set.Ioi (0 : ℝ) =>
        (⟨(0, p.1, 0, p.2.val), Or.inl ⟨ne_of_gt hε, rfl, rfl, ne_of_gt p.2.property⟩⟩ :
          ↥(db47Model (ε, b.2)))) '' Set.univ := by
      ext q; simp only [Set.mem_image, Set.mem_univ, true_and]; constructor
      · intro hq
        have hq' : q.val.1 = 0 ∧ q.val.2.2.1 = 0 := by
          rcases q.property with ⟨_, h1, h2, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · exact ⟨h1, h2⟩
          · exfalso; have := congrArg Prod.fst h0; dsimp at this; linarith
          · exfalso; dsimp at h0; linarith
          · exfalso; dsimp at h0; linarith
        refine ⟨(q.val.2.1, ⟨q.val.2.2.2, hq⟩), ?_⟩
        apply Subtype.ext; rcases q with ⟨⟨w, z, p1, p2⟩, _⟩; dsimp at hq'
        refine Prod.ext hq'.1.symm (Prod.ext rfl (Prod.ext hq'.2.symm rfl))
      · rintro ⟨⟨z, ⟨p2, hp2⟩⟩, rfl⟩; exact hp2
    rw [himg]
    refine hpre.image _ (Continuous.continuousOn ?_)
    refine Continuous.subtype_mk ?_ _; fun_prop
  have hSneg : IsPreconnected Sneg := by
    have hpre : IsPreconnected (Set.univ : Set (ℝ × Set.Iio (0 : ℝ))) := by
      haveI : ConnectedSpace (Set.Iio (0 : ℝ)) :=
        Subtype.connectedSpace ⟨⟨-1, by norm_num⟩, isPreconnected_Iio⟩
      exact isPreconnected_univ
    have himg : Sneg = (fun p : ℝ × Set.Iio (0 : ℝ) =>
        (⟨(0, p.1, 0, p.2.val), Or.inl ⟨ne_of_gt hε, rfl, rfl, ne_of_lt p.2.property⟩⟩ :
          ↥(db47Model (ε, b.2)))) '' Set.univ := by
      ext q; simp only [Set.mem_image, Set.mem_univ, true_and]; constructor
      · intro hq
        have hq' : q.val.1 = 0 ∧ q.val.2.2.1 = 0 := by
          rcases q.property with ⟨_, h1, h2, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · exact ⟨h1, h2⟩
          · exfalso; have := congrArg Prod.fst h0; dsimp at this; linarith
          · exfalso; dsimp at h0; linarith
          · exfalso; dsimp at h0; linarith
        refine ⟨(q.val.2.1, ⟨q.val.2.2.2, hq⟩), ?_⟩
        apply Subtype.ext; rcases q with ⟨⟨w, z, p1, p2⟩, _⟩; dsimp at hq'
        refine Prod.ext hq'.1.symm (Prod.ext rfl (Prod.ext hq'.2.symm rfl))
      · rintro ⟨⟨z, ⟨p2, hp2⟩⟩, rfl⟩; exact hp2
    rw [himg]
    refine hpre.image _ (Continuous.continuousOn ?_)
    refine Continuous.subtype_mk ?_ _; fun_prop
  let qpos : ↥(db47Model (ε, b.2)) := ⟨(0, 0, 0, 1), Or.inl ⟨ne_of_gt hε, rfl, rfl, one_ne_zero⟩⟩
  let qneg : ↥(db47Model (ε, b.2)) := ⟨(0, 0, 0, -1), Or.inl ⟨ne_of_gt hε, rfl, rfl, by norm_num [db47p2]⟩⟩
  have hFval : ∀ x : ↥(db47Model (ε, b.2)), F x = F qpos ∨ F x = F qneg := by
    intro x
    have hxne : x.val.2.2.2 ≠ 0 := by
      rcases x.property with ⟨_, _, _, h3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact h3
      · exfalso; have := congrArg Prod.fst h0; dsimp at this; linarith
      · exfalso; dsimp at h0; linarith
      · exfalso; dsimp at h0; linarith
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · right
      exact IsPreconnected.subsingleton (hSneg.image F hF.continuousOn)
        ⟨x, hlt, rfl⟩ ⟨qneg, by norm_num [Sneg, qneg], rfl⟩
    · left
      exact IsPreconnected.subsingleton (hSpos.image F hF.continuousOn)
        ⟨x, hgt, rfl⟩ ⟨qpos, by norm_num [Spos, qpos], rfl⟩
  have h0 : ∃ x, F x = 0 := ⟨hmod.symm ⟨(0, 0, 1, 0), Or.inr (Or.inr (Or.inr ⟨hb1, hb2, rfl, Or.inr rfl⟩))⟩, by
    dsimp [F]; rw [hmod.apply_symm_apply]; simp [g]⟩
  have h1 : ∃ x, F x = 1 := ⟨hmod.symm ⟨(0, 0, -1, 0), Or.inr (Or.inr (Or.inr ⟨hb1, hb2, rfl, Or.inl rfl⟩))⟩, by
    dsimp [F]; rw [hmod.apply_symm_apply]; simp [g]⟩
  have h2 : ∃ x, F x = 2 := ⟨hmod.symm ⟨(0, -1, 0, 1), Or.inr (Or.inr (Or.inl ⟨hb1, rfl, one_ne_zero, Or.inr ⟨hb2, rfl⟩⟩))⟩, by
    dsimp [F]; rw [hmod.apply_symm_apply]; simp [g]⟩
  rcases h0 with ⟨x0, hx0⟩
  rcases h1 with ⟨x1, hx1⟩
  rcases h2 with ⟨x2, hx2⟩
  have c0 := hFval x0; rw [hx0] at c0
  have c1 := hFval x1; rw [hx1] at c1
  have c2 := hFval x2; rw [hx2] at c2
  rcases c0 with h0a | h0b <;> rcases c1 with h1a | h1b <;> rcases c2 with h2a | h2b
  · exact absurd (h0a.trans h1a.symm) (by decide)
  · exact absurd (h0a.trans h1a.symm) (by decide)
  · exact absurd (h0a.trans h2a.symm) (by decide)
  · exact absurd (h1b.trans h2b.symm) (by decide)
  · exact absurd (h1a.trans h2a.symm) (by decide)
  · exact absurd (h0b.trans h2b.symm) (by decide)
  · exact absurd (h0b.trans h1b.symm) (by decide)
  · exact absurd (h0b.trans h1b.symm) (by decide)

-- Failure of localProduct true at (0, b2) with 0 < b2
private lemma db47_not_localProduct_true_pos (b : DB47Level) (hb1 : b.1 = 0) (hb2 : 0 < b.2) :
    ¬ db47LocalProduct true b := by
  rintro ⟨U, hU, hbU, e, he⟩
  rcases db47_exists_eps hU hbU hb1 with ⟨ε, hε, hεU⟩
  let q : DB47Phase := (-(2 * b.2 + ε ^ 2) / ε, 0, ε, 1)
  let p0 : DB47Phase := db47Coord.symm q
  have hmom : db47mom p0 = (ε, b.2) := by
    apply db47_mom_of_coord
    · dsimp [q]; ring
    · dsimp [q]; field_simp [ne_of_gt hε]; ring
  have hpU : db47mom p0 ∈ U := hmom ▸ hεU
  have hdisc0 : db47disc p0 = 0 := by
    rw [db47Coord_disc, db47Coord.apply_symm_apply]; dsimp [q]; ring
  have hge0 : 0 ≤ db47disc (e ⟨p0, hpU⟩).2.val :=
    ((he ⟨p0, hpU⟩).2 rfl).1.mp (by rw [hdisc0])
  have ⟨h1, h2⟩ := db47_fiber_eq (e ⟨p0, hpU⟩).2.property
  rw [hb1] at h1 h2
  have hp2 : (db47Coord (e ⟨p0, hpU⟩).2.val).2.2.2 ≠ 0 := by
    intro h0; rw [h0] at h2; nlinarith
  have hp1 : (db47Coord (e ⟨p0, hpU⟩).2.val).2.2.1 = 0 :=
    (mul_eq_zero.mp h1).resolve_right hp2
  have hzpos : 0 < (db47Coord (e ⟨p0, hpU⟩).2.val).2.1 := by
    rw [hp1] at h2
    have hsq : 0 < (db47Coord (e ⟨p0, hpU⟩).2.val).2.2.2 ^ 2 := sq_pos_of_ne_zero hp2
    nlinarith
  rw [db47Coord_disc] at hge0
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨db47Coord, fun p => ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, db47Coord_h0 p, db47Coord_f0 p⟩
  · exact db47_crit
  · exact db47_fiber_class
  · intro b
    constructor
    · intro hnot
      by_contra h
      push Not at h
      by_cases hb1 : b.1 = 0
      · exact hnot (db47_localProduct_pos b hb1 (h hb1))
      · exact hnot (db47_localProduct_nz false b hb1)
    · rintro ⟨hb1, hb2⟩
      rcases lt_or_eq_of_le hb2 with hlt | heq
      · exact db47_not_localProduct_neg b hb1 hlt
      · have hb0 : b = (0, 0) := Prod.ext hb1 heq
        rw [hb0]
        exact db47_not_localProduct_zero
  · intro b
    constructor
    · intro hnot
      by_contra hb1
      exact hnot (db47_localProduct_nz true b hb1)
    · intro hb1
      rcases lt_trichotomy b.2 0 with hlt | heq | hgt
      · intro ⟨U, hU, hbU, e, he⟩
        exact db47_not_localProduct_neg b hb1 hlt
          ⟨U, hU, hbU, e, fun p => ⟨(he p).1, fun h => Bool.noConfusion h⟩⟩
      · intro ⟨U, hU, hbU, e, he⟩
        have hb0 : b = (0, 0) := Prod.ext hb1 heq
        subst hb0
        exact db47_not_localProduct_zero
          ⟨U, hU, hbU, e, fun p => ⟨(he p).1, fun h => Bool.noConfusion h⟩⟩
      · exact db47_not_localProduct_true_pos b hb1 hgt
