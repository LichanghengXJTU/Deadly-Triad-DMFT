DeclarePositive["kc", "ka", "cw", "cp"];
forcevec = {{cw*kc}, {cp*ka}};
Qouter = Dot[forcevec, Transpose[forcevec]];
Qexplicit = {{cw^2*kc^2, cw*cp*kc*ka}, {cw*cp*kc*ka, cp^2*ka^2}};
Qdiff = Qouter - Qexplicit;
Qnorm = Tr[Dot[Transpose[Qdiff], Qdiff]];
AssertZero["ngq_step05_trace_Q_order_params", Simplify[Qnorm]];
