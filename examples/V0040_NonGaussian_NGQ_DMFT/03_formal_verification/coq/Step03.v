From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record NGQParams := {
  q_sN : R;
  q_sM : R;
  q_B : R;
  q_sigpi2 : R;
  q_Fhat : R;
  q_Fnext : R;
  q_inext : R;
  q_gamma : R;
  q_rho : R;
  q_Ftr : R;
  q_Dhat : R;
  q_Dcur : R;
  q_rval : R;
  q_wcur : R;
  q_phinext : R;
  q_phicur : R;
  q_Thhat : R;
  q_taucur : R;
  q_bp : R;
  q_thpicur : R;
  q_psicur : R;
  q_bm : R;
  q_thmucur : R;
  q_what : R;
  q_wnext : R;
  q_etaw : R;
  q_feta : R;
  q_etapi : R;
  q_thpihat : R;
  q_thpinext : R;
  q_Ract : R;
  q_thmuhat : R;
  q_thmunext : R;
  q_etahat : R;
  q_etanext : R;
  q_etacur : R;
  q_etaf : R;
  q_fetanex : R;
  q_psinext : R
}.

Definition JphiNGQ (q : NGQParams) : R :=
  (q_Dhat q * q_wcur q) / q_sN q
  - (q_etaw q / q_B q / q_sN q) * q_feta q * q_rho q * q_Dcur q * q_what q.

Definition JphipNGQ (q : NGQParams) : R :=
  - ((q_gamma q * q_Dhat q * q_wcur q) / q_sN q).

Definition JpsiNGQ (q : NGQParams) : R :=
  - ((q_Thhat q * (q_thpicur q - q_thmucur q)) / q_sM q)
  - (q_etapi q / q_B q / q_sM q) * q_Ftr q * q_rho q * q_Dcur q * q_Ract q / q_sigpi2 q * q_thpihat q.

Definition JpsipNGQ (q : NGQParams) : R :=
  - ((q_etaf q / q_B q / q_sM q) *
     (q_inext q + q_gamma q * q_rho q * q_feta q - q_fetanex q) *
     q_etahat q).

Definition StotNGQ (q : NGQParams) : R :=
  q_Fhat q * (q_Fnext q - q_inext q - q_gamma q * q_rho q * q_Ftr q)
  + q_Dhat q * (q_Dcur q - q_rval q
       - q_gamma q * q_wcur q * q_phinext q / q_sN q
       + q_wcur q * q_phicur q / q_sN q)
  + q_Thhat q * (q_taucur q
       - (q_bp q + q_thpicur q * q_psicur q / q_sM q)
       + (q_bm q + q_thmucur q * q_psicur q / q_sM q))
  + q_what q * (q_wnext q - q_wcur q
       - q_etaw q / q_B q / q_sN q * q_feta q * q_rho q * q_Dcur q * q_phicur q)
  + q_thpihat q * (q_thpinext q - q_thpicur q
       - q_etapi q / q_B q / q_sM q * q_Ftr q * q_rho q * q_Dcur q * q_Ract q / q_sigpi2 q * q_psicur q)
  + q_thmuhat q * (q_thmunext q - q_thmucur q)
  + q_etahat q * (q_etanext q - q_etacur q
       - q_etaf q / q_B q / q_sM q * (q_inext q + q_gamma q * q_rho q * q_feta q - q_fetanex q) * q_psinext q).

Definition SkinNGQ (q : NGQParams) : R :=
  q_Fhat q * (q_Fnext q - q_inext q - q_gamma q * q_rho q * q_Ftr q)
  + q_Dhat q * (q_Dcur q - q_rval q)
  + q_Thhat q * (q_taucur q - q_bp q + q_bm q)
  + q_what q * (q_wnext q - q_wcur q)
  + q_thpihat q * (q_thpinext q - q_thpicur q)
  + q_thmuhat q * (q_thmunext q - q_thmucur q)
  + q_etahat q * (q_etanext q - q_etacur q).

Definition SfeatNGQ (q : NGQParams) : R :=
  JphiNGQ q * q_phicur q
  + JphipNGQ q * q_phinext q
  + JpsiNGQ q * q_psicur q
  + JpsipNGQ q * q_psinext q.

Theorem v0040_ngq_step03_fourier_trace_split :
  forall q : NGQParams,
    q_sN q <> 0 ->
    q_sM q <> 0 ->
    q_B q <> 0 ->
    q_sigpi2 q <> 0 ->
    StotNGQ q = SkinNGQ q + SfeatNGQ q.
Proof.
  intros q HsN HsM HB Hsig.
  unfold StotNGQ.
  unfold SkinNGQ.
  unfold SfeatNGQ.
  unfold JphiNGQ.
  unfold JphipNGQ.
  unfold JpsiNGQ.
  unfold JpsipNGQ.
  field; repeat split; try assumption; try nra; try lra.
Qed.
