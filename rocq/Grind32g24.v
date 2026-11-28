(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64as. *)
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
               Grind32e3 Grind32e57 Grind32e7 Grind32m2 Grind32g23.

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

Lemma CASCADE64as : forall w,
  hsteps (HB [6607; 1105; 569; 33; 19; 0] 936494 1 1864629 ((2901952, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [1864629; 936494; 6607; 1105; 569; 33; 19; 0] 2901951 1 3 (repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 1376: sTUP *)
  apply (hsteps_trans _ (HC [6607; 1105; 569; 33; 19; 0] 936494 1864628 2 ((2901950, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X160.
    rewrite NUM64X161.
    apply (sTUP [6607; 1105; 569; 33; 19; 0] 936494 1864629 2901952 2 ((1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1377: hGRIND_even 932312 *)
  apply (hsteps_trans _ (HB [6607; 1105; 569; 33; 19; 0] 936493 1 1864628 ((2, 2) :: (2901950, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X162.
    rewrite NUM64X163.
    apply (hGRIND_even 932312 [6607; 1105; 569; 33; 19; 0] 936493 ((2901950, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1378: P TUP2_1 *)
  apply (hsteps_trans _ (HC [936494; 6607; 1105; 569; 33; 19; 0] 1864628 1 2 ((2901948, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X164.
    rewrite NUM64X165.
    rewrite NUM64X166.
    apply (sTUP2_1 [6607; 1105; 569; 33; 19; 0] 936493 1864627 2901950 ((1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1379: P TDN *)
  apply (hsteps_trans _ (HB [936494; 6607; 1105; 569; 33; 19; 0] 1864628 1 4 ((2901948, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    apply (sTDN [936494; 6607; 1105; 569; 33; 19; 0] 1864628 ((2901948, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
  }
  (* step 1380: sTUP *)
  apply (hsteps_trans _ (HC [936494; 6607; 1105; 569; 33; 19; 0] 1864628 3 2 ((2901946, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X167.
    apply (sTUP [936494; 6607; 1105; 569; 33; 19; 0] 1864628 4 2901948 2 ((1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
  }
  (* step 1381: CLEANG_even 1450972 *)
  apply (hsteps_trans _ (HB [936494; 6607; 1105; 569; 33; 19; 0] 1864628 1 2901950 ((2, 2) :: (1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)).
  {
    rewrite NUM64X168.
    rewrite NUM64X169.
    apply (CLEANG_even 1450972 [936494; 6607; 1105; 569; 33; 19; 0] 1864628 ((1, 1) :: repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); exact P64s1381.
  }
  (* step 1382: P TRANS2_1 *)
  rewrite NUM64X170.
  rewrite NUM64X171.
  rewrite NUM64X172.
  apply (sTRANS2_1 [936494; 6607; 1105; 569; 33; 19; 0] 1864628 2901949 1 (repeat (1, 2) 6981620 ++ (39373928, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64at: steps 1383-1383 of the CASCADE64 chain. *)
