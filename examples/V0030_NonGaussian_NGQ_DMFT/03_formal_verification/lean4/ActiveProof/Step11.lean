import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

def step11_v0030_matMul (_rows inner _cols : ℕ) (A B : Mat) : Mat :=
  fun i j => sumN inner (fun k => A i k * B k j)

def step11_v0030_matTranspose (A : Mat) : Mat :=
  fun i j => A j i

def step11_v0030_matTrace (n : ℕ) (A : Mat) : ℝ :=
  sumN n (fun i => A i i)

def step11_v0030_cramerTmax (R : ℕ) (I : ℝ) : ℝ :=
  Real.log (R : ℝ) / I

def step11_v0030_gramLHS (N1 Nmid : ℕ)
    (Kphi Mone Kpsi Mtwo : Mat) : ℝ :=
  step11_v0030_matTrace N1
    (step11_v0030_matMul N1 Nmid N1
      (step11_v0030_matMul N1 N1 Nmid Kphi Mone)
      (step11_v0030_matTranspose
        (step11_v0030_matMul N1 Nmid Nmid Mtwo
          (step11_v0030_matTranspose Kpsi))))

def step11_v0030_gramRHS (N1 Nmid : ℕ)
    (Kphi Mone Kpsi Mtwo : Mat) : ℝ :=
  step11_v0030_matTrace N1
    (step11_v0030_matMul N1 N1 N1 Kphi
      (step11_v0030_matMul N1 Nmid N1 Mone
        (step11_v0030_matMul Nmid Nmid N1 Kpsi
          (step11_v0030_matTranspose Mtwo))))

theorem step11_v0030_sumN_mul_sumN (N M : ℕ) (f g : ℕ → ℝ) :
    sumN N f * sumN M g =
      sumN N (fun i => sumN M (fun j => f i * g j)) := by
  calc
    sumN N f * sumN M g = sumN N (fun i => f i * sumN M g) := by
      exact (sumN_scale_r N (sumN M g) f).symm
    _ = sumN N (fun i => sumN M (fun j => f i * g j)) := by
      apply sumN_ext
      intro i hi
      exact (sumN_scale_l M (f i) g).symm

theorem step11_v0030_sumN_swap_four (N1 Nmid : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    sumN N1 (fun i => sumN Nmid (fun j =>
      sumN N1 (fun a => sumN Nmid (fun l => f i j a l)))) =
    sumN N1 (fun i => sumN N1 (fun a =>
      sumN Nmid (fun j => sumN Nmid (fun l => f i j a l)))) := by
  apply sumN_ext
  intro i hi
  exact sumN_comm Nmid N1 (fun j a => sumN Nmid (fun l => f i j a l))

theorem step11_v0030_cramer_weights_sum_eq_one
    (R : ℕ) (c : ℕ → ℝ) (D : ℝ) (hD : D ≠ 0)
    (hDdef : D = sumN R (fun r => Real.exp (-(R : ℝ) * c r)))
    (w : ℕ → ℝ)
    (hw : ∀ q, w q = Real.exp (-(R : ℝ) * c q) / D) :
    sumN R w = 1 := by
  calc
    sumN R w = sumN R (fun q => Real.exp (-(R : ℝ) * c q) / D) := by
      apply sumN_ext
      intro q hq
      exact hw q
    _ = sumN R (fun q => (1 / D) * Real.exp (-(R : ℝ) * c q)) := by
      apply sumN_ext
      intro q hq
      ring
    _ = (1 / D) * sumN R (fun q => Real.exp (-(R : ℝ) * c q)) := by
      exact sumN_scale_l R (1 / D) (fun q => Real.exp (-(R : ℝ) * c q))
    _ = (1 / D) * D := by
      rw [← hDdef]
    _ = 1 := by
      field_simp [hD]

theorem step11_v0030_gram_isometry (N1 Nmid : ℕ)
    (Kphi Mone Kpsi Mtwo : Mat) :
    step11_v0030_gramLHS N1 Nmid Kphi Mone Kpsi Mtwo =
      step11_v0030_gramRHS N1 Nmid Kphi Mone Kpsi Mtwo := by
  let F : ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun i j a l => (Kphi i a * Mone a j) * (Mtwo i l * Kpsi j l)
  have hL :
      step11_v0030_gramLHS N1 Nmid Kphi Mone Kpsi Mtwo =
        sumN N1 (fun i => sumN Nmid (fun j =>
          sumN N1 (fun a => sumN Nmid (fun l => F i j a l)))) := by
    dsimp only [step11_v0030_gramLHS, step11_v0030_matTrace,
      step11_v0030_matMul, step11_v0030_matTranspose]
    apply sumN_ext
    intro i hi
    apply sumN_ext
    intro j hj
    simpa only [F] using
      (step11_v0030_sumN_mul_sumN N1 Nmid
        (fun a => Kphi i a * Mone a j)
        (fun l => Mtwo i l * Kpsi j l))
  have hR :
      step11_v0030_gramRHS N1 Nmid Kphi Mone Kpsi Mtwo =
        sumN N1 (fun i => sumN N1 (fun a =>
          sumN Nmid (fun j => sumN Nmid (fun l => F i j a l)))) := by
    dsimp only [step11_v0030_gramRHS, step11_v0030_matTrace,
      step11_v0030_matMul, step11_v0030_matTranspose]
    apply sumN_ext
    intro i hi
    apply sumN_ext
    intro a ha
    calc
      Kphi i a * sumN Nmid (fun j =>
          Mone a j * sumN Nmid (fun l => Kpsi j l * Mtwo i l))
        = sumN Nmid (fun j => Kphi i a *
            (Mone a j * sumN Nmid (fun l => Kpsi j l * Mtwo i l))) := by
            rw [← sumN_scale_l Nmid (Kphi i a)
              (fun j => Mone a j *
                sumN Nmid (fun l => Kpsi j l * Mtwo i l))]
      _ = sumN Nmid (fun j =>
            sumN Nmid (fun l => F i j a l)) := by
            apply sumN_ext
            intro j hj
            calc
              Kphi i a * (Mone a j *
                  sumN Nmid (fun l => Kpsi j l * Mtwo i l))
                = Kphi i a * (sumN Nmid (fun l =>
                    Mone a j * (Kpsi j l * Mtwo i l))) := by
                    rw [sumN_scale_l Nmid (Mone a j)
                      (fun l => Kpsi j l * Mtwo i l)]
              _ = sumN Nmid (fun l => Kphi i a *
                    (Mone a j * (Kpsi j l * Mtwo i l))) := by
                    rw [← sumN_scale_l Nmid (Kphi i a)
                      (fun l => Mone a j * (Kpsi j l * Mtwo i l))]
              _ = sumN Nmid (fun l => F i j a l) := by
                    apply sumN_ext
                    intro l hl
                    dsimp only [F]
                    ring
  calc
    step11_v0030_gramLHS N1 Nmid Kphi Mone Kpsi Mtwo =
        sumN N1 (fun i => sumN Nmid (fun j =>
          sumN N1 (fun a => sumN Nmid (fun l => F i j a l)))) := hL
    _ = sumN N1 (fun i => sumN N1 (fun a =>
          sumN Nmid (fun j => sumN Nmid (fun l => F i j a l)))) :=
        step11_v0030_sumN_swap_four N1 Nmid F
    _ = step11_v0030_gramRHS N1 Nmid Kphi Mone Kpsi Mtwo := hR.symm

theorem v0030_ngq_step11_cramer_quenched_and_gram_isometry
    (R N1 Nmid : ℕ) (I : ℝ) (hI : I ≠ 0)
    (c : ℕ → ℝ) (D : ℝ) (hD : D ≠ 0)
    (hDdef : D = sumN R (fun r => Real.exp (-(R : ℝ) * c r)))
    (w : ℕ → ℝ)
    (hw : ∀ q, w q = Real.exp (-(R : ℝ) * c q) / D)
    (Kphi Mone Kpsi Mtwo : Mat) :
    (step11_v0030_cramerTmax R I * I = Real.log (R : ℝ)) ∧
    (sumN R w = 1) ∧
    (step11_v0030_gramLHS N1 Nmid Kphi Mone Kpsi Mtwo =
      step11_v0030_gramRHS N1 Nmid Kphi Mone Kpsi Mtwo) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [step11_v0030_cramerTmax]
    field_simp [hI]
  · exact step11_v0030_cramer_weights_sum_eq_one R c D hD hDdef w hw
  · exact step11_v0030_gram_isometry N1 Nmid Kphi Mone Kpsi Mtwo

end V0030Cert
