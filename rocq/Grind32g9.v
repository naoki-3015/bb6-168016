(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64r. *)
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
               Grind32e24 Grind32e36 Grind32e37 Grind32e38 Grind32e39 Grind32e5 Grind32e6 Grind32e7 Grind32rep Grind32g8.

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

Lemma CASCADE64r : forall w,
  hsteps (HB [139039; 23573; 11928; 163; 73; 48; 5] 992896 1 1646451 ((63215894, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [163; 73; 48; 5] 11928 1 23575 (repeat (1, 2) 139039 ++ (714816, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 531: sTUP *)
  apply (hsteps_trans _ (HC [139039; 23573; 11928; 163; 73; 48; 5] 992896 1646450 2 ((63215892, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X57.
    rewrite NUM64X58.
    apply (sTUP [139039; 23573; 11928; 163; 73; 48; 5] 992896 1646451 63215894 2 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 532: hGRIND_even 823223 *)
  apply (hsteps_trans _ (HB [139039; 23573; 11928; 163; 73; 48; 5] 992895 1 1646450 ((2, 2) :: (63215892, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X59.
    rewrite NUM64X60.
    apply (hGRIND_even 823223 [139039; 23573; 11928; 163; 73; 48; 5] 992895 ((63215892, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 533: P TUP2_1 *)
  apply (hsteps_trans _ (HC [992896; 139039; 23573; 11928; 163; 73; 48; 5] 1646450 1 2 ((63215890, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X61.
    rewrite NUM64X62.
    rewrite NUM64X63.
    apply (sTUP2_1 [139039; 23573; 11928; 163; 73; 48; 5] 992895 1646449 63215892 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 534: P TDN *)
  apply (hsteps_trans _ (HB [992896; 139039; 23573; 11928; 163; 73; 48; 5] 1646450 1 4 ((63215890, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [992896; 139039; 23573; 11928; 163; 73; 48; 5] 1646450 ((63215890, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 535: sTUP *)
  apply (hsteps_trans _ (HC [992896; 139039; 23573; 11928; 163; 73; 48; 5] 1646450 3 2 ((63215888, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X64.
    apply (sTUP [992896; 139039; 23573; 11928; 163; 73; 48; 5] 1646450 4 63215890 2 ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 536: DIPGRIND 1646450 59922988 *)
  apply (hsteps_trans _ (HC [992896; 139039; 23573; 11928; 163; 73; 48; 5] 0 3 2 (repeat (1, 2) 1646450 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X65.
    apply (DIPGRIND 1646450 59922988 [992896; 139039; 23573; 11928; 163; 73; 48; 5] ((1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 537: P PX2A *)
  apply (hsteps_trans _ (HC [23573; 11928; 163; 73; 48; 5] 139038 992894 2 ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64te1. rewrite NUM64te2. rewrite NUM64te3.
    replace ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w)
      with ((1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1646450 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w)
      by (apply REP64e).
    exact (hsteps_step _ _ _ (hPX2A 992893 139038 [23573; 11928; 163; 73; 48; 5] (repeat (1, 2) 1646450 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1) (hsteps_refl _)).
  }
  (* step 538: P PUSH *)
  apply (hsteps_trans _ (HC [23573; 11928; 163; 73; 48; 5] 139037 1 2 ((992892, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X66.
    rewrite NUM64X67.
    apply (sPUSH [23573; 11928; 163; 73; 48; 5] 139037 992894 ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 539: P TDN *)
  apply (hsteps_trans _ (HB [23573; 11928; 163; 73; 48; 5] 139037 1 4 ((992892, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [23573; 11928; 163; 73; 48; 5] 139037 ((992892, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 540: sTUP *)
  apply (hsteps_trans _ (HC [23573; 11928; 163; 73; 48; 5] 139037 3 2 ((992890, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X68.
    apply (sTUP [23573; 11928; 163; 73; 48; 5] 139037 4 992892 2 ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 541: DIPGRIND 139037 714816 *)
  apply (hsteps_trans _ (HC [23573; 11928; 163; 73; 48; 5] 0 3 2 (repeat (1, 2) 139037 ++ (714816, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X69.
    apply (DIPGRIND 139037 714816 [23573; 11928; 163; 73; 48; 5] ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 542: P PX2A *)
  apply (hsteps_trans _ (HC [163; 73; 48; 5] 11927 23571 2 ((1, 1) :: repeat (1, 2) 139039 ++ (714816, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    exact (hsteps_step _ _ _ (hPX2A 23570 11927 [163; 73; 48; 5] (repeat (1, 2) 139037 ++ (714816, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1) (hsteps_refl _)).
  }
  (* step 543: hGRIND 11784 *)
  apply (hsteps_trans _ (HB [163; 73; 48; 5] 11927 1 23574 ((1, 1) :: repeat (1, 2) 139039 ++ (714816, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (hGRIND 11784 [163; 73; 48; 5] 11927 ((1, 1) :: repeat (1, 2) 139039 ++ (714816, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 544: P POP *)
  apply (sPOP1 [163; 73; 48; 5] 11927 23574 (repeat (1, 2) 139039 ++ (714816, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64s: steps 545-545 of the CASCADE64 chain. *)
