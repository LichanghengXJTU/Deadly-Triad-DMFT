import DMFTFoundations
noncomputable section
namespace V0238Cert
open DMFTFoundations

theorem Step03_join (l k f x y z : ℝ) (a : l=k+f) (b : x=y+z) :
    l+x = (k+y)+(f+z) := by rw [a,b]; ring

theorem Step03_addKin (l k f x y : ℝ) (a : l=k+f) (b : x=y) :
    l+x = (k+y)+f := by rw [a,b]; ring

theorem Step03_splitSum (d : ℕ) (x y z : Vec) (h : ∀ i, i < d → x i = y i + z i) :
    sumN d x = sumN d y + sumN d z := by
  rw [← sumN_plus]
  exact sumN_ext d _ _ h

-- V0238 / D / M, critic learned, actor trace. Indices n and b start at zero.
-- Take the coefficient of the common Fourier factor. External sources including the terminal term are separate.
-- The learned update uses the successor feature. Its independent local field constraints are collected below.
theorem v0238_ngq_step03_fourier_trace_split
    (L N M B : ℕ)
    (gamma sigPi etaW etaPi etaMu lam etaF : ℝ)
    (X Xhat : ℕ → Param4)
    (phi psi : ℕ → ℕ → Vec)
    (cur nxt : ℕ → ℕ → ℕ)
    (bPi bMu bPiHat bMuHat : Vec)
    (sampleReward deltaVal tauVal rho rAct delHat tauHat : Mat)
    (interest : Mat)
    (traceIn Fhat : Mat)
    (fCur fNxt fCurHat fNxtHat : Mat) :
    let cw := etaW / ((B : ℝ) * Real.sqrt (N : ℝ));
    let cpi := etaPi / ((B : ℝ) * Real.sqrt (M : ℝ));
    let ceta := etaF / ((B : ℝ) * Real.sqrt (M : ℝ));
    let invM := 1 / Real.sqrt (M : ℝ);
    let traceF := fun (n b : ℕ) => if b = 0 then (if n = 0 then interest n (cur n 0) else traceIn (n-1) B) else traceIn n b;
    let aux := fun (n : ℕ) => (
      ⟨(deltaVal n),
      (tauVal n),
      (delHat n),
      (tauHat n),
      (fun b => fCur n b * rho n b * deltaVal n b),
      (fun b => traceF n b * rho n b * deltaVal n b * rAct n b / (sigPi ^ 2)),
      (fun _ => 0)⟩ : AuxFieldsB);
    let etaForce := fun (n b : ℕ) => interest n (nxt n b) + gamma * rho n b * fCur n b - fNxt n b;
    let zeroHat := fun (_ _ : ℕ) => (0 : ℝ);
    (sumN L (fun n => S_fourier_4sec_step_LHS N M M B gamma 0 1 cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (X (n+1)) (Xhat n) (zero_sources4 n) (aux n)
       (etaForce n) (fNxt n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN M (fun j =>
        -((Xhat n).p4_pi j * (etaPi * lam * ((X n).p4_mu j - (X n).p4_pi j)))
        - (Xhat n).p4_mu j * (etaMu * ((X n).p4_pi j - (X n).p4_mu j))))
    + sumN L (fun n => bPiHat n * (bPi (n+1) - bPi n - etaPi * lam * (bMu n - bPi n))
       + bMuHat n * (bMu (n+1) - bMu n - etaMu * (bPi n - bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        -(delHat n b * sampleReward n b) - tauHat n b * (bMu n - bPi n)))
    + sumN L (fun n => sumN B (fun b =>
        fCurHat n b * (fCur n b - 1 - invM * dot M (X n).p4_aux (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        fNxtHat n b * (fNxt n b - 1 - invM * dot M (X n).p4_aux (psi n (nxt n b)))))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * (traceF n (b+1) - interest n (nxt n b) - gamma * rho n b * traceF n b)))) =
    (sumN L (fun n => S_kin_4sec_step N M M B 0 1 (X n) (X (n+1)) (Xhat n) (zero_sources4 n) (aux n) (fNxt n) (zeroHat n))
    + sumN L (fun n => sumN M (fun j =>
        etaPi * lam * (Xhat n).p4_pi j * ((X n).p4_pi j - (X n).p4_mu j)
        + etaMu * (Xhat n).p4_mu j * ((X n).p4_mu j - (X n).p4_pi j)))
    + sumN L (fun n => bPiHat n * (bPi (n+1) - ((1-etaPi*lam)*bPi n + etaPi*lam*bMu n))
       + bMuHat n * (bMu (n+1) - (etaMu*bPi n + (1-etaMu)*bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        tauHat n b * bPi n - tauHat n b * bMu n - sampleReward n b * delHat n b))
    + sumN L (fun n => sumN B (fun b =>
        fCurHat n b * (fCur n b - 1)))
    + sumN L (fun n => sumN B (fun b =>
        fNxtHat n b * (fNxt n b - 1)))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * traceF n (b+1) - Fhat n b * (interest n (nxt n b) + gamma * rho n b * traceF n b)))) +
    (sumN L (fun n => S_feature_4sec_step N M M B gamma cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (Xhat n) (aux n)
       (etaForce n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN B (fun b =>
        -(invM * fCurHat n b * dot M (X n).p4_aux (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        -(invM * fNxtHat n b * dot M (X n).p4_aux (psi n (nxt n b)))))) := by
  dsimp only
  apply Step03_addKin
  apply Step03_join
  apply Step03_join
  apply Step03_addKin
  apply Step03_addKin
  apply Step03_addKin
  · apply eq41_multi_iteration_fourier_4sec_split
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
    intro b _
    ring
  · apply Step03_splitSum
    intro n _
    apply Step03_splitSum
    intro b _
    ring
  · apply sumN_ext
    intro n _
    apply sumN_ext
    intro b _
    ring

end V0238Cert
end
