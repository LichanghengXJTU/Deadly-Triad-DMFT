import DMFTFoundations

noncomputable section
namespace V0224Cert
open DMFTFoundations

/- Local scalar charges for the configured multipliers at each visit.
   Tracking has zero sample force for either orientation of a cross block. The full physical product
   of any ordered coordinate pair is treated separately below. -/
theorem step05_local_blocks (B : ℕ) (sig2 gamma : ℝ) (x feta fnext iNext rho delta Ract gOther : Vec) :
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (1 + x b / 2) ^ 2 * (rho b * delta b) ^ 2)) ∧
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (1 + x b / 2) * (feta b) * (rho b * delta b) * (rho b * delta b * Ract b / sig2))) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (feta b) * (1 + x b / 2) * (rho b * delta b * Ract b / sig2) * (rho b * delta b))) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b * Ract b / sig2) ^ 2)) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) ^ 2) =
     sumN B (fun b => (iNext b - fnext b)^2 + 2 * (iNext b - fnext b) * gamma * rho b * feta b + gamma^2 * (rho b)^2 * (feta b)^2)) ∧
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (1 + x b / 2) * (rho b * delta b) * (iNext b - fnext b) + (1 + x b / 2) * (rho b * delta b) * gamma * rho b * feta b)) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b * Ract b / sig2) * (iNext b - fnext b) + (feta b) * (rho b * delta b * Ract b / sig2) * gamma * rho b * feta b)) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (iNext b - fnext b) * (1 + x b / 2) * (rho b * delta b) + gamma * rho b * feta b * (1 + x b / 2) * (rho b * delta b))) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (iNext b - fnext b) * (feta b) * (rho b * delta b * Ract b / sig2) + gamma * rho b * feta b * (feta b) * (rho b * delta b * Ract b / sig2))) ∧
    (sumN B (fun b => 0 * gOther b) =
     sumN B (fun b => 0)) ∧
    (sumN B (fun b => gOther b * 0) =
     sumN B (fun b => 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply sumN_ext; intro b _; ring

end V0224Cert

namespace V0224Cert
open DMFTFoundations
/- For one role, p and q enumerate all (visit, state-slot) pairs, K is
   the slot Gram, and columns i and a enumerate sector-time pairs. In
   the policy role X includes both target and behavior. -/
noncomputable def step05_mix (D : ℕ) (a X : Mat) : Mat :=
  fun p j => sumN D (fun i => a p i * X i j)
noncomputable def step05_add (A F : Mat) : Mat := fun p j => A p j + F p j
noncomputable def step05_bil (P W : ℕ) (K A F : Mat) : ℝ :=
  sumN P (fun p => sumN P (fun q => K p q * dot W (A p) (F q)))
noncomputable def step05_op (P W D E : ℕ) (K a b X Y : Mat) : ℝ :=
  sumN D (fun i => sumN E (fun j => dot W (X i) (Y j) *
    sumN P (fun p => sumN P (fun q => a p i * K p q * b q j))))

private theorem step05_mixDot (W D p : ℕ) (a X : Mat) (v : Vec) :
    dot W (step05_mix D a X p) v =
      sumN D (fun i => a p i * dot W (X i) v) := by
  unfold dot step05_mix
  calc
    _ = sumN W (fun k => sumN D (fun i => a p i * X i k * v k)) := by
      apply sumN_ext
      intro k _
      rw [sumN_scale_r]
    _ = _ := by
      rw [sumN_comm]
      apply sumN_ext
      intro i _
      rw [← sumN_scale_l]
      apply sumN_ext
      intro k _
      ring

private theorem step05_exchange (P D : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    sumN P (fun p => sumN P (fun q => sumN D (fun i => f p q i))) =
    sumN D (fun i => sumN P (fun p => sumN P (fun q => f p q i))) := by
  rw [sumN_comm D P]
  apply sumN_ext
  intro p _
  exact sumN_comm P D (f p)

private theorem step05_group (P W D E : ℕ) (K a b X Y : Mat) :
    step05_bil P W K (step05_mix D a X) (step05_mix E b Y) = step05_op P W D E K a b X Y := by
  unfold step05_bil step05_op
  calc
    _ = sumN P (fun p => sumN P (fun q =>
      sumN D (fun i => sumN E (fun j =>
        dot W (X i) (Y j) * (a p i * K p q * b q j))))) := by
      apply sumN_ext
      intro p _
      apply sumN_ext
      intro q _
      rw [step05_mixDot, ← sumN_scale_l]
      apply sumN_ext
      intro i _
      rw [dot_comm, step05_mixDot, ← sumN_scale_l, ← sumN_scale_l]
      apply sumN_ext
      intro j _
      rw [dot_comm W (Y j)]
      ring
    _ = _ := by
      rw [step05_exchange P D]
      apply sumN_ext
      intro i _
      rw [step05_exchange P E]
      apply sumN_ext
      intro j _
      rw [← sumN_scale_l]
      apply sumN_ext
      intro p _
      rw [sumN_scale_l]

private theorem step05_expand (P W : ℕ) (K A F : Mat)
    (sym : ∀ p q, K p q = K q p) :
    step05_bil P W K (step05_add A F) (step05_add A F) =
      step05_bil P W K A A + 2 * step05_bil P W K F A + step05_bil P W K F F := by
  have swap : step05_bil P W K A F = step05_bil P W K F A := by
    unfold step05_bil
    rw [sumN_comm]
    apply sumN_ext
    intro p _
    apply sumN_ext
    intro q _
    rw [sym q p, dot_comm]
  rw [show 2 * step05_bil P W K F A = step05_bil P W K A F + step05_bil P W K F A by rw [swap]; ring]
  unfold step05_bil step05_add
  simp only [← sumN_plus]
  apply sumN_ext
  intro p _
  apply sumN_ext
  intro q _
  rw [dot_add_l, dot_add_r, dot_add_r]
  ring

theorem v0224_step05_grouped_order_parameters :
    (∀ (P W D E B : ℕ) (K alpha beta X Xhat : Mat),
      0 < B → (∀ p q, K p q = K q p) →
      -(1/2) * step05_bil P W K
        (step05_add (step05_mix D alpha X) (step05_mix E beta Xhat))
        (step05_add (step05_mix D alpha X) (step05_mix E beta Xhat)) =
      -(1/2) * step05_op P W D D K alpha alpha X X
      - step05_op P W E D K beta alpha Xhat X
      - ((B:ℝ) / 2) * (step05_op P W E E K beta beta Xhat Xhat / (B:ℝ))) ∧
    (∀ (B : ℕ) (F G : Vec), 0 < B →
      (sumN B F / (B:ℝ)) * (sumN B G / (B:ℝ)) =
        sumN B (fun b => sumN B (fun c => F b * G c)) / (B:ℝ)^2) ∧
    (∀ (B : ℕ) (sig2 gamma : ℝ) (x feta fnext iNext rho delta Ract gOther : Vec),
      (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (1 + x b / 2) ^ 2 * (rho b * delta b) ^ 2)) ∧
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (1 + x b / 2) * (feta b) * (rho b * delta b) * (rho b * delta b * Ract b / sig2))) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (feta b) * (1 + x b / 2) * (rho b * delta b * Ract b / sig2) * (rho b * delta b))) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b * Ract b / sig2) ^ 2)) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) ^ 2) =
     sumN B (fun b => (iNext b - fnext b)^2 + 2 * (iNext b - fnext b) * gamma * rho b * feta b + gamma^2 * (rho b)^2 * (feta b)^2)) ∧
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (1 + x b / 2) * (rho b * delta b) * (iNext b - fnext b) + (1 + x b / 2) * (rho b * delta b) * gamma * rho b * feta b)) ∧
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b * Ract b / sig2) * (iNext b - fnext b) + (feta b) * (rho b * delta b * Ract b / sig2) * gamma * rho b * feta b)) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (iNext b - fnext b) * (1 + x b / 2) * (rho b * delta b) + gamma * rho b * feta b * (1 + x b / 2) * (rho b * delta b))) ∧
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (iNext b - fnext b) * (feta b) * (rho b * delta b * Ract b / sig2) + gamma * rho b * feta b * (feta b) * (rho b * delta b * Ract b / sig2))) ∧
    (sumN B (fun b => 0 * gOther b) =
     sumN B (fun b => 0)) ∧
    (sumN B (fun b => gOther b * 0) =
     sumN B (fun b => 0))) := by
  refine ⟨?_, ?_, @step05_local_blocks⟩
  · intro P W D E B K alpha beta X Xhat hB sym
    rw [step05_expand _ _ _ _ _ sym, step05_group, step05_group, step05_group]
    have nz : (B:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · intro B F G _
    rw [← sumN_mul_prod]
    ring

end V0224Cert
