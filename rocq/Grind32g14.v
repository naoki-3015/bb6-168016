(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64ae. *)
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
               Grind32e11 Grind32e16 Grind32e25 Grind32g13.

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

Lemma CASCADE64ae : forall w,
  hsteps (HB [22351; 6277; 3778; 536; 83; 33; 19; 0] 342150 1 681077 ((111506, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [681077; 342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 111505 1 3 (repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 1083: sTUP *)
  apply (hsteps_trans _ (HC [22351; 6277; 3778; 536; 83; 33; 19; 0] 342150 681076 2 ((111504, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X91.
    replace ((111504, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((111506 - 2, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
    apply (sTUP [22351; 6277; 3778; 536; 83; 33; 19; 0] 342150 681077 111506 2 ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1084: hGRIND_even 340536 *)
  apply (hsteps_trans _ (HB [22351; 6277; 3778; 536; 83; 33; 19; 0] 342149 1 681076 ((2, 2) :: (111504, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X92.
    rewrite NUM64X93.
    apply (hGRIND_even 340536 [22351; 6277; 3778; 536; 83; 33; 19; 0] 342149 ((111504, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1085: P TUP2_1 *)
  apply (hsteps_trans _ (HC [342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 681076 1 2 ((111502, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X94.
    rewrite NUM64X95.
    replace ((111502, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((111504 - 2, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
    apply (sTUP2_1 [22351; 6277; 3778; 536; 83; 33; 19; 0] 342149 681075 111504 ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1086: P TDN *)
  apply (hsteps_trans _ (HB [342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 681076 1 4 ((111502, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 681076 ((111502, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 1087: sTUP *)
  apply (hsteps_trans _ (HC [342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 681076 3 2 ((111500, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    replace ((111500, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) with ((111502 - 2, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) by sec_eq.
    apply (sTUP [342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 681076 4 111502 2 ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1088: CLEANG_even 55749 *)
  apply (hsteps_trans _ (HB [342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 681076 1 111504 ((2, 2) :: (1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X96.
    rewrite NUM64X97.
    apply (CLEANG_even 55749 [342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 681076 ((1, 1) :: repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1089: P TRANS2_1 *)
  rewrite NUM64X98.
  rewrite NUM64X99.
  rewrite NUM64X100.
  apply (sTRANS2_1 [342150; 22351; 6277; 3778; 536; 83; 33; 19; 0] 681076 111503 1 (repeat (1, 2) 1646452 ++ (59922988, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64af: steps 1090-1090 of the CASCADE64 chain. *)
