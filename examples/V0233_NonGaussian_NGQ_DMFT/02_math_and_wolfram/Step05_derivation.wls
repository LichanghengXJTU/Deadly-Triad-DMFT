DeclarePositive["kct", "kat", "hwn", "hpn"];
Qww = kct^2 * hwn^2;
Qpp = kat^2 * hpn^2;
Qwp = kct*kat*hwn*hpn;
grouped = Qww + Qpp + 2*Qwp;
expandedSq = Expand[(kct*hwn + kat*hpn)^2];
AssertZero["ngq_step05_trace_Q_order_params", Simplify[grouped - expandedSq]];
