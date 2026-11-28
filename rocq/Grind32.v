(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64a. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind32e1 Grind32e12 Grind32e15 Grind32e16 Grind32e23 Grind32e26 Grind32e27 Grind32e28 Grind32e29 Grind32e30 Grind32rep.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE64a : forall w,
  hsteps (HC [842094153; 130856035; 65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 0 3 2 (repeat (1, 2) 1191297118 ++ w) 1)
         (HB [5526; 626; 189; 112; 33; 19; 0] 57668 1 101325 (repeat (1, 2) 349423 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 1: P PX2A *)
  apply (hsteps_trans _ (HC [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 130856034 842094151 2 ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64ta1. rewrite NUM64ta2. rewrite NUM64ta3.
    replace ((1, 1) :: repeat (1, 2) 1191297120 ++ w)
      with ((1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1191297118 ++ w)
      by (apply REP64a).
    exact (hsteps_step _ _ _ (hPX2A 842094150 130856034 [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] (repeat (1, 2) 1191297118 ++ w) 1) (hsteps_refl _)).
  }
  (* step 2: P PUSH *)
  apply (hsteps_trans _ (HC [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 130856033 1 2 ((842094149, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X1.
    rewrite NUM64X2.
    apply (sPUSH [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 130856033 842094151 ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 3: P TDN *)
  apply (hsteps_trans _ (HB [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 130856033 1 4 ((842094149, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 130856033 ((842094149, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 4: sTUP *)
  apply (hsteps_trans _ (HC [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 130856033 3 2 ((842094147, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X3.
    apply (sTUP [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 130856033 4 842094149 2 ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 5: DIPGRIND 130856033 580382081 *)
  apply (hsteps_trans _ (HC [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 0 3 2 (repeat (1, 2) 130856033 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X4.
    apply (DIPGRIND 130856033 580382081 [65515088; 349423; 101323; 57668; 5526; 626; 189; 112; 33; 19; 0] ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 6: P PX2A *)
  apply (hsteps_trans _ (HC [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 349422 65515086 2 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64tb1. rewrite NUM64tb2. rewrite NUM64tb3.
    replace ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w)
      with ((1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 130856033 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w)
      by (apply REP64b).
    exact (hsteps_step _ _ _ (hPX2A 65515085 349422 [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] (repeat (1, 2) 130856033 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1) (hsteps_refl _)).
  }
  (* step 7: P PUSH *)
  apply (hsteps_trans _ (HC [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 349421 1 2 ((65515084, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X5.
    rewrite NUM64X6.
    apply (sPUSH [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 349421 65515086 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 8: P TDN *)
  apply (hsteps_trans _ (HB [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 349421 1 4 ((65515084, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 349421 ((65515084, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 9: sTUP *)
  apply (hsteps_trans _ (HC [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 349421 3 2 ((65515082, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X7.
    apply (sTUP [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 349421 4 65515084 2 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 10: DIPGRIND 349421 64816240 *)
  apply (hsteps_trans _ (HC [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] 0 3 2 (repeat (1, 2) 349421 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X8.
    apply (DIPGRIND 349421 64816240 [101323; 57668; 5526; 626; 189; 112; 33; 19; 0] ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 11: P PX2A *)
  apply (hsteps_trans _ (HC [5526; 626; 189; 112; 33; 19; 0] 57667 101321 2 ((1, 1) :: repeat (1, 2) 349423 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64tc1. rewrite NUM64tc2. rewrite NUM64tc3.
    replace ((1, 1) :: repeat (1, 2) 349423 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w)
      with ((1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 349421 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w)
      by (apply REP64c).
    exact (hsteps_step _ _ _ (hPX2A 101320 57667 [5526; 626; 189; 112; 33; 19; 0] (repeat (1, 2) 349421 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1) (hsteps_refl _)).
  }
  (* step 12: hGRIND 50659 *)
  apply (hsteps_trans _ (HB [5526; 626; 189; 112; 33; 19; 0] 57667 1 101324 ((1, 1) :: repeat (1, 2) 349423 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X9.
    rewrite NUM64X10.
    apply (hGRIND 50659 [5526; 626; 189; 112; 33; 19; 0] 57667 ((1, 1) :: repeat (1, 2) 349423 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 13: P POP *)
  rewrite NUM64X11.
  apply (sPOP1 [5526; 626; 189; 112; 33; 19; 0] 57667 101324 (repeat (1, 2) 349423 ++ (64816240, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64b: steps 14-14 of the CASCADE64 chain. *)
