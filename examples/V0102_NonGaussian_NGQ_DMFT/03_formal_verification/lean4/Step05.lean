import DMFTFoundations

noncomputable section

namespace V0102Cert

open DMFTFoundations

def Step05_kcVec (F rho Delta : ℕ → ℝ) : ℕ → ℝ :=
  fun b => F b * rho b * Delta b

def Step05_kaVec (feta rho Delta R : ℕ → ℝ) : ℕ → ℝ :=
  fun b => feta b * rho b * Delta b * R b

def Step05_resVec (iNext feta fNext rho : ℕ → ℝ) (gamma : ℝ) : ℕ → ℝ :=
  fun b => iNext b + gamma * rho b * feta b - fNext b

def Step05_Kstar (x : ℕ → ℝ) (s s' : ℕ) : ℝ :=
  1 + x s * x s' + (if s = s' then 1 else 0)

def Step05_Kseq (x : ℕ → ℝ) (u v : ℕ → ℕ) : ℕ → ℕ → ℝ :=
  fun b m => Step05_Kstar x (u b) (v m)

def Step05_aw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step05_ap (B M : ℕ) (eta_pi sig_pi2 : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2)

def Step05_ae (B M : ℕ) (eta_f : ℝ) : ℝ :=
  (-eta_f) / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step05_scale (a : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  fun b => a * u b

def Step05_Qdouble (B : ℕ) (K : ℕ → ℕ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  sumN B (fun b => sumN B (fun m => u b * v m * K b m))

def Step05_Qscaled (B : ℕ) (K : ℕ → ℕ → ℝ) (a c : ℝ) (u v : ℕ → ℝ) : ℝ :=
  Step05_Qdouble B K (Step05_scale a u) (Step05_scale c v)

theorem v0102_ngq_step05_trace_Q_parameters
    (N M B : ℕ)
    (eta_w eta_pi eta_f sig_pi2 gamma : ℝ) (hsp : sig_pi2 ≠ 0)
    (F feta iNext fNext rho Delta R : ℕ → ℝ)
    (x : ℕ → ℝ) (s sNext : ℕ → ℕ) :
    (Step05_Qscaled B (Step05_Kseq x s s)
        (Step05_aw B N eta_w) (Step05_aw B N eta_w)
        (Step05_kcVec F rho Delta) (Step05_kcVec F rho Delta) =
      (eta_w ^ 2 / ((B : ℝ) ^ 2 * (N : ℝ))) *
        Step05_Qdouble B (Step05_Kseq x s s)
          (Step05_kcVec F rho Delta) (Step05_kcVec F rho Delta))
    ∧
    (Step05_Qscaled B (Step05_Kseq x s s)
        (Step05_ap B M eta_pi sig_pi2) (Step05_ap B M eta_pi sig_pi2)
        (Step05_kaVec feta rho Delta R) (Step05_kaVec feta rho Delta R) =
      (eta_pi ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 ^ 2)) *
        Step05_Qdouble B (Step05_Kseq x s s)
          (Step05_kaVec feta rho Delta R) (Step05_kaVec feta rho Delta R))
    ∧
    (Step05_Qscaled B (Step05_Kseq x s s)
        (Step05_aw B N eta_w) (Step05_ap B M eta_pi sig_pi2)
        (Step05_kcVec F rho Delta) (Step05_kaVec feta rho Delta R) =
      (eta_w * eta_pi /
          ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi2)) *
        Step05_Qdouble B (Step05_Kseq x s s)
          (Step05_kcVec F rho Delta) (Step05_kaVec feta rho Delta R))
    ∧
    (Step05_Qscaled B (Step05_Kseq x sNext sNext)
        (Step05_ae B M eta_f) (Step05_ae B M eta_f)
        (Step05_resVec iNext feta fNext rho gamma)
        (Step05_resVec iNext feta fNext rho gamma) =
      (eta_f ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ))) *
        Step05_Qdouble B (Step05_Kseq x sNext sNext)
          (Step05_resVec iNext feta fNext rho gamma)
          (Step05_resVec iNext feta fNext rho gamma))
    ∧
    (Step05_Qscaled B (Step05_Kseq x s sNext)
        (Step05_aw B N eta_w) (Step05_ae B M eta_f)
        (Step05_kcVec F rho Delta) (Step05_resVec iNext feta fNext rho gamma) =
      ((-eta_w * eta_f) /
          ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ))) *
        Step05_Qdouble B (Step05_Kseq x s sNext)
          (Step05_kcVec F rho Delta) (Step05_resVec iNext feta fNext rho gamma))
    ∧
    (Step05_Qscaled B (Step05_Kseq x s sNext)
        (Step05_ap B M eta_pi sig_pi2) (Step05_ae B M eta_f)
        (Step05_kaVec feta rho Delta R) (Step05_resVec iNext feta fNext rho gamma) =
      ((-eta_pi * eta_f) / ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2)) *
        Step05_Qdouble B (Step05_Kseq x s sNext)
          (Step05_kaVec feta rho Delta R) (Step05_resVec iNext feta fNext rho gamma))
    ∧
    (sumN B (fun b =>
        (eta_f * Step05_resVec iNext feta fNext rho gamma b) *
          (eta_f * Step05_resVec iNext feta fNext rho gamma b)) =
      sumN B (fun b =>
        eta_f ^ 2 *
          ((iNext b - fNext b) ^ 2 +
            2 * gamma * rho b * feta b * (iNext b - fNext b) +
            gamma ^ 2 * (rho b) ^ 2 * (feta b) ^ 2))) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hscale2 :
      ∀ (a : ℝ) (u : ℕ → ℝ) (K : ℕ → ℕ → ℝ),
        Step05_Qscaled B K a a u u = (a * a) * Step05_Qdouble B K u u := by
    intro a u K
    unfold Step05_Qscaled Step05_Qdouble Step05_scale
    calc
      sumN B (fun b => sumN B (fun m => (a * u b) * (a * u m) * K b m))
          = sumN B (fun b =>
              (a * a) * sumN B (fun m => u b * u m * K b m)) := by
            apply sumN_ext
            intro b hb
            calc
              sumN B (fun m => (a * u b) * (a * u m) * K b m)
                  = sumN B (fun m =>
                      (a * a) * (u b * u m * K b m)) := by
                    apply sumN_ext
                    intro m hm
                    ring
              _ = (a * a) *
                    sumN B (fun m => u b * u m * K b m) := by
                    exact sumN_scale_l B (a * a)
                      (fun m => u b * u m * K b m)
      _ = (a * a) *
            sumN B (fun b => sumN B (fun m => u b * u m * K b m)) := by
            exact sumN_scale_l B (a * a)
              (fun b => sumN B (fun m => u b * u m * K b m))
  have hscalecross :
      ∀ (a c : ℝ) (u v : ℕ → ℝ) (K : ℕ → ℕ → ℝ),
        Step05_Qscaled B K a c u v =
          (a * c) * Step05_Qdouble B K u v := by
    intro a c u v K
    unfold Step05_Qscaled Step05_Qdouble Step05_scale
    calc
      sumN B (fun b => sumN B (fun m => (a * u b) * (c * v m) * K b m))
          = sumN B (fun b =>
              (a * c) * sumN B (fun m => u b * v m * K b m)) := by
            apply sumN_ext
            intro b hb
            calc
              sumN B (fun m => (a * u b) * (c * v m) * K b m)
                  = sumN B (fun m =>
                      (a * c) * (u b * v m * K b m)) := by
                    apply sumN_ext
                    intro m hm
                    ring
              _ = (a * c) *
                    sumN B (fun m => u b * v m * K b m) := by
                    exact sumN_scale_l B (a * c)
                      (fun m => u b * v m * K b m)
      _ = (a * c) *
            sumN B (fun b => sumN B (fun m => u b * v m * K b m)) := by
            exact sumN_scale_l B (a * c)
              (fun b => sumN B (fun m => u b * v m * K b m))
  have hdenN :
      ((B : ℝ) * Real.sqrt (N : ℝ)) ^ 2 =
        (B : ℝ) ^ 2 * (N : ℝ) := by
    calc
      ((B : ℝ) * Real.sqrt (N : ℝ)) ^ 2
          = (B : ℝ) ^ 2 * (Real.sqrt (N : ℝ)) ^ 2 := by ring
      _ = (B : ℝ) ^ 2 * (N : ℝ) := by
        rw [Real.sq_sqrt hN0]
  have hdenM :
      ((B : ℝ) * Real.sqrt (M : ℝ)) ^ 2 =
        (B : ℝ) ^ 2 * (M : ℝ) := by
    calc
      ((B : ℝ) * Real.sqrt (M : ℝ)) ^ 2
          = (B : ℝ) ^ 2 * (Real.sqrt (M : ℝ)) ^ 2 := by ring
      _ = (B : ℝ) ^ 2 * (M : ℝ) := by
        rw [Real.sq_sqrt hM0]
  have hdenP :
      ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) ^ 2 =
        (B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 ^ 2 := by
    calc
      ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) ^ 2
          = (B : ℝ) ^ 2 * (Real.sqrt (M : ℝ)) ^ 2 * sig_pi2 ^ 2 := by ring
      _ = (B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 ^ 2 := by
        rw [Real.sq_sqrt hM0]
  have haw2 :
      Step05_aw B N eta_w * Step05_aw B N eta_w =
        eta_w ^ 2 / ((B : ℝ) ^ 2 * (N : ℝ)) := by
    unfold Step05_aw
    calc
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) *
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
          = (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) ^ 2 := by ring
      _ = eta_w ^ 2 /
            (((B : ℝ) * Real.sqrt (N : ℝ)) ^ 2) := by
            rw [div_pow]
      _ = eta_w ^ 2 / ((B : ℝ) ^ 2 * (N : ℝ)) := by
            rw [hdenN]
  have hap2 :
      Step05_ap B M eta_pi sig_pi2 * Step05_ap B M eta_pi sig_pi2 =
        eta_pi ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 ^ 2) := by
    unfold Step05_ap
    calc
      eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2))
          = (eta_pi /
              ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2)) ^ 2 := by ring
      _ = eta_pi ^ 2 /
            (((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) ^ 2) := by
            rw [div_pow]
      _ = eta_pi ^ 2 /
            ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 ^ 2) := by
            rw [hdenP]
  have hae2 :
      Step05_ae B M eta_f * Step05_ae B M eta_f =
        eta_f ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ)) := by
    unfold Step05_ae
    calc
      (-eta_f) / ((B : ℝ) * Real.sqrt (M : ℝ)) *
          ((-eta_f) / ((B : ℝ) * Real.sqrt (M : ℝ)))
          = ((-eta_f) /
              ((B : ℝ) * Real.sqrt (M : ℝ))) ^ 2 := by ring
      _ = (-eta_f) ^ 2 /
            (((B : ℝ) * Real.sqrt (M : ℝ)) ^ 2) := by
            rw [div_pow]
      _ = (-eta_f) ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ)) := by
            rw [hdenM]
      _ = eta_f ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ)) := by ring
  have haw_ap :
      Step05_aw B N eta_w * Step05_ap B M eta_pi sig_pi2 =
        eta_w * eta_pi /
          ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) := by
    unfold Step05_aw Step05_ap
    calc
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2))
          = eta_w * eta_pi /
              (((B : ℝ) * Real.sqrt (N : ℝ)) *
                ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2)) := by
            rw [div_mul_div_comm]
      _ = eta_w * eta_pi /
            ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) *
              Real.sqrt (M : ℝ) * sig_pi2) := by
            have hD :
                ((B : ℝ) * Real.sqrt (N : ℝ)) *
                    ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) =
                  (B : ℝ) ^ 2 * Real.sqrt (N : ℝ) *
                    Real.sqrt (M : ℝ) * sig_pi2 := by ring
            rw [hD]
  have haw_ae :
      Step05_aw B N eta_w * Step05_ae B M eta_f =
        (-eta_w * eta_f) /
          ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ)) := by
    unfold Step05_aw Step05_ae
    calc
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) *
          ((-eta_f) / ((B : ℝ) * Real.sqrt (M : ℝ)))
          = eta_w * (-eta_f) /
              (((B : ℝ) * Real.sqrt (N : ℝ)) *
                ((B : ℝ) * Real.sqrt (M : ℝ))) := by
            rw [div_mul_div_comm]
      _ = (-eta_w * eta_f) /
            ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ)) := by
            have hnum : eta_w * (-eta_f) = -eta_w * eta_f := by ring
            have hD :
                ((B : ℝ) * Real.sqrt (N : ℝ)) *
                    ((B : ℝ) * Real.sqrt (M : ℝ)) =
                  (B : ℝ) ^ 2 * Real.sqrt (N : ℝ) *
                    Real.sqrt (M : ℝ) := by ring
            rw [hnum, hD]
  have hap_ae :
      Step05_ap B M eta_pi sig_pi2 * Step05_ae B M eta_f =
        (-eta_pi * eta_f) /
          ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2) := by
    unfold Step05_ap Step05_ae
    calc
      eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) *
          ((-eta_f) / ((B : ℝ) * Real.sqrt (M : ℝ)))
          = eta_pi * (-eta_f) /
              (((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) *
                ((B : ℝ) * Real.sqrt (M : ℝ))) := by
            rw [div_mul_div_comm]
      _ = (-eta_pi * eta_f) /
            ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2) := by
            have hnum : eta_pi * (-eta_f) = -eta_pi * eta_f := by ring
            have hD :
                ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) *
                    ((B : ℝ) * Real.sqrt (M : ℝ)) =
                  (B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 := by
              calc
                ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi2) *
                    ((B : ℝ) * Real.sqrt (M : ℝ))
                    = (B : ℝ) ^ 2 * (Real.sqrt (M : ℝ)) ^ 2 *
                        sig_pi2 := by ring
                _ = (B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 := by
                    rw [Real.sq_sqrt hM0]
            rw [hnum, hD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      Step05_Qscaled B (Step05_Kseq x s s)
          (Step05_aw B N eta_w) (Step05_aw B N eta_w)
          (Step05_kcVec F rho Delta) (Step05_kcVec F rho Delta)
          = (Step05_aw B N eta_w * Step05_aw B N eta_w) *
              Step05_Qdouble B (Step05_Kseq x s s)
                (Step05_kcVec F rho Delta) (Step05_kcVec F rho Delta) := by
            exact hscale2 (Step05_aw B N eta_w)
              (Step05_kcVec F rho Delta) (Step05_Kseq x s s)
      _ = (eta_w ^ 2 / ((B : ℝ) ^ 2 * (N : ℝ))) *
              Step05_Qdouble B (Step05_Kseq x s s)
                (Step05_kcVec F rho Delta) (Step05_kcVec F rho Delta) := by
            rw [haw2]
  · calc
      Step05_Qscaled B (Step05_Kseq x s s)
          (Step05_ap B M eta_pi sig_pi2) (Step05_ap B M eta_pi sig_pi2)
          (Step05_kaVec feta rho Delta R) (Step05_kaVec feta rho Delta R)
          = (Step05_ap B M eta_pi sig_pi2 *
                Step05_ap B M eta_pi sig_pi2) *
              Step05_Qdouble B (Step05_Kseq x s s)
                (Step05_kaVec feta rho Delta R) (Step05_kaVec feta rho Delta R) := by
            exact hscale2 (Step05_ap B M eta_pi sig_pi2)
              (Step05_kaVec feta rho Delta R) (Step05_Kseq x s s)
      _ = (eta_pi ^ 2 /
              ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 ^ 2)) *
              Step05_Qdouble B (Step05_Kseq x s s)
                (Step05_kaVec feta rho Delta R) (Step05_kaVec feta rho Delta R) := by
            rw [hap2]
  · calc
      Step05_Qscaled B (Step05_Kseq x s s)
          (Step05_aw B N eta_w) (Step05_ap B M eta_pi sig_pi2)
          (Step05_kcVec F rho Delta) (Step05_kaVec feta rho Delta R)
          = (Step05_aw B N eta_w * Step05_ap B M eta_pi sig_pi2) *
              Step05_Qdouble B (Step05_Kseq x s s)
                (Step05_kcVec F rho Delta) (Step05_kaVec feta rho Delta R) := by
            exact hscalecross (Step05_aw B N eta_w)
              (Step05_ap B M eta_pi sig_pi2)
              (Step05_kcVec F rho Delta) (Step05_kaVec feta rho Delta R)
              (Step05_Kseq x s s)
      _ = (eta_w * eta_pi /
              ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) *
                Real.sqrt (M : ℝ) * sig_pi2)) *
              Step05_Qdouble B (Step05_Kseq x s s)
                (Step05_kcVec F rho Delta) (Step05_kaVec feta rho Delta R) := by
            rw [haw_ap]
  · calc
      Step05_Qscaled B (Step05_Kseq x sNext sNext)
          (Step05_ae B M eta_f) (Step05_ae B M eta_f)
          (Step05_resVec iNext feta fNext rho gamma)
          (Step05_resVec iNext feta fNext rho gamma)
          = (Step05_ae B M eta_f * Step05_ae B M eta_f) *
              Step05_Qdouble B (Step05_Kseq x sNext sNext)
                (Step05_resVec iNext feta fNext rho gamma)
                (Step05_resVec iNext feta fNext rho gamma) := by
            exact hscale2 (Step05_ae B M eta_f)
              (Step05_resVec iNext feta fNext rho gamma)
              (Step05_Kseq x sNext sNext)
      _ = (eta_f ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ))) *
              Step05_Qdouble B (Step05_Kseq x sNext sNext)
                (Step05_resVec iNext feta fNext rho gamma)
                (Step05_resVec iNext feta fNext rho gamma) := by
            rw [hae2]
  · calc
      Step05_Qscaled B (Step05_Kseq x s sNext)
          (Step05_aw B N eta_w) (Step05_ae B M eta_f)
          (Step05_kcVec F rho Delta) (Step05_resVec iNext feta fNext rho gamma)
          = (Step05_aw B N eta_w * Step05_ae B M eta_f) *
              Step05_Qdouble B (Step05_Kseq x s sNext)
                (Step05_kcVec F rho Delta)
                (Step05_resVec iNext feta fNext rho gamma) := by
            exact hscalecross (Step05_aw B N eta_w) (Step05_ae B M eta_f)
              (Step05_kcVec F rho Delta)
              (Step05_resVec iNext feta fNext rho gamma)
              (Step05_Kseq x s sNext)
      _ = ((-eta_w * eta_f) /
              ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ))) *
              Step05_Qdouble B (Step05_Kseq x s sNext)
                (Step05_kcVec F rho Delta)
                (Step05_resVec iNext feta fNext rho gamma) := by
            rw [haw_ae]
  · calc
      Step05_Qscaled B (Step05_Kseq x s sNext)
          (Step05_ap B M eta_pi sig_pi2) (Step05_ae B M eta_f)
          (Step05_kaVec feta rho Delta R)
          (Step05_resVec iNext feta fNext rho gamma)
          = (Step05_ap B M eta_pi sig_pi2 * Step05_ae B M eta_f) *
              Step05_Qdouble B (Step05_Kseq x s sNext)
                (Step05_kaVec feta rho Delta R)
                (Step05_resVec iNext feta fNext rho gamma) := by
            exact hscalecross (Step05_ap B M eta_pi sig_pi2)
              (Step05_ae B M eta_f)
              (Step05_kaVec feta rho Delta R)
              (Step05_resVec iNext feta fNext rho gamma)
              (Step05_Kseq x s sNext)
      _ = ((-eta_pi * eta_f) /
              ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2)) *
              Step05_Qdouble B (Step05_Kseq x s sNext)
                (Step05_kaVec feta rho Delta R)
                (Step05_resVec iNext feta fNext rho gamma) := by
            rw [hap_ae]
  · apply sumN_ext
    intro b hb
    have h38 := (eq38_learned_4sector_coupled_second_moment_expansion
      eta_w eta_pi eta_f sig_pi2 (F b) (feta b) (rho b) (Delta b) (R b)
      (iNext b) (feta b) (fNext b) gamma hsp).1
    have hres :
        Step05_resVec iNext feta fNext rho gamma b =
          (iNext b - fNext b) + gamma * rho b * feta b := by
      unfold Step05_resVec
      ring
    rw [hres]
    simpa [pow_two] using h38

end V0102Cert
