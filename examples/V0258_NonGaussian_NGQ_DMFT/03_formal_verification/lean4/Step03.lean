import DMFTFoundations
noncomputable section
namespace V0258Cert
open DMFTFoundations

theorem Step03_join (l k f x y z : ℝ) (a : l=k+f) (b : x=y+z) :
    l+x = (k+y)+(f+z) := by rw [a,b]; ring

theorem Step03_addKin (l k f x y : ℝ) (a : l=k+f) (b : x=y) :
    l+x = (k+y)+f := by rw [a,b]; ring

theorem Step03_splitSum (d : ℕ) (x y z : Vec) (h : ∀ i, i < d → x i = y i + z i) :
    sumN d x = sumN d y + sumN d z := by
  rw [← sumN_plus]
  exact sumN_ext d _ _ h

-- V0258 / D / T, critic trace, actor trace. Indices n and b start at zero.
-- Take the coefficient of the common Fourier factor. External sources including the terminal term are separate.
theorem v0258_ngq_step03_fourier_trace_split
    (L N M B Sdim : ℕ)
    (gamma sigPi etaW etaPi etaMu lam : ℝ)
    (X Xhat : ℕ → Param3)
    (phi psi : ℕ → ℕ → Vec)
    (cur nxt : ℕ → ℕ → ℕ)
    (bPi bMu bPiHat bMuHat : Vec)
    (sampleReward deltaVal tauVal rho rAct delHat tauHat : Mat)
    (interest : Mat)
    (traceF Fhat : Mat)
    (initHat : Vec)
    (mPi mMu mPiHat mMuHat : Mat) :
    let cw := etaW / ((B : ℝ) * Real.sqrt (N : ℝ));
    let cpi := etaPi / ((B : ℝ) * Real.sqrt (M : ℝ));
    let invM := 1 / Real.sqrt (M : ℝ);
    let aux := fun (n : ℕ) => (
      ⟨(deltaVal n),
      (tauVal n),
      (delHat n),
      (fun _ => 0),
      (fun b => traceF n b * rho n b * deltaVal n b),
      (fun b => traceF n b * rho n b * deltaVal n b * rAct n b / (sigPi ^ 2)),
      (fun _ => 0)⟩ : AuxFieldsB);
    (sumN L (fun n => S_fourier_step_LHS N M B gamma 0 cw cpi 0
       (phi n) (psi n) (fun _ => 0) (X n) (X (n+1)) (Xhat n) (zero_sources n) (aux n) (cur n) (nxt n))
    + sumN L (fun n => sumN M (fun j =>
        -((Xhat n).p_pi j * (etaPi * lam * ((X n).p_mu j - (X n).p_pi j)))
        - (Xhat n).p_mu j * (etaMu * ((X n).p_pi j - (X n).p_mu j))))
    + sumN L (fun n => bPiHat n * (bPi (n+1) - bPi n - etaPi * lam * (bMu n - bPi n))
       + bMuHat n * (bMu (n+1) - bMu n - etaMu * (bPi n - bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        -(delHat n b * sampleReward n b) + tauHat n b * (tauVal n b - mMu n (cur n b) + mPi n (cur n b))))
    + sumN L (fun n => sumN Sdim (fun s =>
        mPiHat n s * (mPi n s - bPi n - invM * dot M (X n).p_pi (psi n s))))
    + sumN L (fun n => sumN Sdim (fun s =>
        mMuHat n s * (mMu n s - bMu n - invM * dot M (X n).p_mu (psi n s))))
    + sumN L (fun n => initHat n * (traceF n 0 - interest n (cur n 0)))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * (traceF n (b+1) - interest n (nxt n b) - gamma * rho n b * traceF n b)))) =
    (sumN L (fun n => S_kin_src_aux_step N M B 0 (X n) (X (n+1)) (Xhat n) (zero_sources n) (aux n))
    + sumN L (fun n => sumN M (fun j =>
        etaPi * lam * (Xhat n).p_pi j * ((X n).p_pi j - (X n).p_mu j)
        + etaMu * (Xhat n).p_mu j * ((X n).p_mu j - (X n).p_pi j)))
    + sumN L (fun n => bPiHat n * (bPi (n+1) - ((1-etaPi*lam)*bPi n + etaPi*lam*bMu n))
       + bMuHat n * (bMu (n+1) - (etaMu*bPi n + (1-etaMu)*bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        tauHat n b * (tauVal n b + mPi n (cur n b) - mMu n (cur n b)) - sampleReward n b * delHat n b))
    + sumN L (fun n => sumN Sdim (fun s =>
        mPiHat n s * (mPi n s - bPi n)))
    + sumN L (fun n => sumN Sdim (fun s =>
        mMuHat n s * (mMu n s - bMu n)))
    + sumN L (fun n => initHat n * traceF n 0 - initHat n * interest n (cur n 0))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * traceF n (b+1) - Fhat n b * (interest n (nxt n b) + gamma * rho n b * traceF n b)))) +
    (sumN L (fun n => S_feature_linear_step N M B gamma cw cpi 0
       (phi n) (psi n) (fun _ => 0) (X n) (Xhat n) (aux n) (cur n) (nxt n))
    + sumN L (fun n => sumN Sdim (fun s =>
        -(invM * mPiHat n s * dot M (X n).p_pi (psi n s))))
    + sumN L (fun n => sumN Sdim (fun s =>
        -(invM * mMuHat n s * dot M (X n).p_mu (psi n s))))) := by
  dsimp only
  apply Step03_addKin
  apply Step03_addKin
  apply Step03_join
  apply Step03_join
  apply Step03_addKin
  apply Step03_addKin
  apply Step03_addKin
  · apply eq07b_multi_iteration_fourier_split
  · apply sumN_ext
    intro n _
    apply sumN_ext
    intro j _
    ring
  · apply sumN_ext
    intro n _
    ring
  · apply sumN_ext
    intro n _
    apply sumN_ext
    intro b _
    ring
  · apply Step03_splitSum
    intro n _
    apply Step03_splitSum
    intro s _
    ring
  · apply Step03_splitSum
    intro n _
    apply Step03_splitSum
    intro s _
    ring
  · apply sumN_ext
    intro n _
    ring
  · apply sumN_ext
    intro n _
    apply sumN_ext
    intro b _
    ring

end V0258Cert
end
