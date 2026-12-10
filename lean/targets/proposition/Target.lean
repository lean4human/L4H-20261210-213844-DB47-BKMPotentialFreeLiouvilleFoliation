import Mathlib

def wishpool_target_prop : Prop := (
let Phase := ℝ × ℝ × ℝ × ℝ
let Level := ℝ × ℝ
let w : Phase → ℝ := fun p => p.1
let z : Phase → ℝ := fun p => p.2.1
let p1 : Phase → ℝ := fun p => p.2.2.1
let p2 : Phase → ℝ := fun p => p.2.2.2
let h0 : Phase → ℝ := fun p => (2 * p1 p * p2 p + w p * (p2 p) ^ 2) / 2
let f0 : Phase → ℝ := fun p =>
  (-((p1 p) ^ 2) - 2 * w p * p1 p * p2 p + (z p - (w p) ^ 2) * (p2 p) ^ 2) / 2
let momentum : Phase → Level := fun p => (h0 p, f0 p)
let discriminant : Phase → ℝ := fun p => (w p) ^ 2 - 4 * z p
let zeroSection : Phase → Prop := fun p => p1 p = 0 ∧ p2 p = 0
let Fiber := fun (b : Level) => {p : Phase // momentum p = b}
-- In the model, the four coordinate projections have the order (x, y, u, v).
let model : Level → Set Phase := fun b =>
  {q | (b.1 ≠ 0 ∧ w q = 0 ∧ p1 q = 0 ∧ p2 q ≠ 0) ∨
    (b = (0, 0) ∧ p1 q = 0 ∧ (p2 q = 0 ∨ z q = 0)) ∨
    (b.1 = 0 ∧ p1 q = 0 ∧ p2 q ≠ 0 ∧
      ((0 < b.2 ∧ z q = 1) ∨ (b.2 < 0 ∧ z q = -1))) ∨
    (b.1 = 0 ∧ b.2 < 0 ∧ p2 q = 0 ∧ (p1 q = -1 ∨ p1 q = 1))}
let localProduct : Bool → Level → Prop := fun preserveRegions b =>
  ∃ U : Set Level, IsOpen U ∧ b ∈ U ∧
    ∃ e : {p : Phase // momentum p ∈ U} ≃ₜ ({c : Level // c ∈ U} × Fiber b),
      ∀ p : {p : Phase // momentum p ∈ U},
        (e p).1.val = momentum p.val ∧
          (preserveRegions = true →
            ((0 ≤ discriminant p.val ↔ 0 ≤ discriminant (e p).2.val) ∧
              (discriminant p.val = 0 ↔ discriminant (e p).2.val = 0)))
-- A global change of cotangent coordinates gives the joint family.
(∃ e : Phase ≃ₜ Phase, ∀ p : Phase,
  let q := e p
  w q = w p ∧ z q = z p - (w p) ^ 2 / 4 ∧
    p1 q = p1 p + w p * p2 p / 2 ∧ p2 q = p2 p ∧
    h0 p = p1 q * p2 q ∧
    2 * f0 p = z q * (p2 q) ^ 2 - w q * h0 p - (p1 q) ^ 2) ∧
(∀ p : Phase,
  (∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    a • fderiv ℝ h0 p + b • fderiv ℝ f0 p = 0) ↔ zeroSection p) ∧
-- Every full fiber is classified with its two regional parts and its critical set.
(∀ b : Level,
  ∃ e : Fiber b ≃ₜ ↥(model b), ∀ p : Fiber b,
    (0 ≤ discriminant p.val ↔ z (e p).val ≤ 0) ∧
    (discriminant p.val = 0 ↔ z (e p).val = 0) ∧
    (zeroSection p.val ↔ b = (0, 0) ∧ p2 (e p).val = 0)) ∧
-- Local topological triviality of the full map and of the map with regions marked.
(∀ b : Level, (¬ localProduct false b) ↔ b.1 = 0 ∧ b.2 ≤ 0) ∧
(∀ b : Level, (¬ localProduct true b) ↔ b.1 = 0)

)
